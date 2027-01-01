# How far uphill before Mario can come back for the star?

**No exact minimum or maximum is known for all controller histories.** We can answer two narrower questions. First, how high must Mario be beside the exposed star? Second, where could his last flight start if it follows one of the familiar movement patterns? The second question depends heavily on speed.

**The least demanding of these six final flights needs a launch surface at least 1,148 units above the room.** The [new cuboid calculation](climb-cuboids.md) replaces 799 with a threshold for each case. Under the road assumptions the climb caps at 709.0855 on either side. That leaves 438.9145 before allowing for the difference between projected and measured height. The west and east records are 467.934 and 501.996 below 1,148 respectively. We have no controller route from that height to the star.

## At the star

Use the [waiting box star](return-freefall.md), centered at (−6385, −4165, 5770). The floor in the room is Y −4587 and the raised deck is −4484. BBMaths suggested working backward from a pickup region. Here we use the whole rounded collision disk of radius 117, including its parts outside the inscribed square.

| Event inside that disk | Lowest feet Y | Above the room | Above the deck |
| --- | ---: | ---: | ---: |
| Direct contact with the normal 160-unit hitbox | −4325 | 262 | 159 |
| Start a fresh stationary ground pound with all 110 units of lift | −4435 | 152 | 49 |

A successful route must actually meet the contact test. In the second row Mario still has to press Z in an action that accepts it, remain in range and rise into contact. Getting higher elsewhere cannot replace that.

[Jump kicks on the stairs](kick-climb.md) illustrate the distinction. At sample 4473 Mario is only 8.524 horizontal units from the center at Y −4424. He meets the second row's position test by 11 units but cannot pound. His remaining direct shortfall is 99. From the room floor, his three kicks in this sequence start at −4587, −4535 and −4484.

## Where could the last flight start?

[ReturnHeight](../proofs/ReturnHeight.v) checks all 1,126 static triangles on each of the JP and US maps, including rail tops. It bounds how high Mario can still be by the time he enters the disk. It deliberately gives him the best X imaginable, two extra units of height relative to the projected support and a one-time allowance of 150 units in Z. Count actual net movement toward increasing Z, including wall corrections.

| Final movement | Rate for the 2,560-unit bound | Higher rate, direct | Higher rate, pound start |
| --- | ---: | ---: | ---: |
| Ordinary gravity, initial upward velocity 0 through 30 | 150 | 234 | 173 |
| Slide kick without a rebound | 135 | 242 | 199 |
| One ordinary butt-slide rebound | 110 | 192 | 158 |

Take the **192** example. Start counting at takeoff and include both legs of the bounce. Over ten updates, the test allows a total Z gain of **150 + 192 × 10 = 2,070**. The 150 is granted once for the entire trip. Even moving straight toward increasing Z at 200 for ten updates, covering 2,000 units, fits. At a diagonal, only the Z part counts. The signed forward speed shown on the overlay can differ from this travel because Mario may move sideways or backward, an update may get cut short and walls can push him. These are exclusion tests. Going farther than this allowance leaves the test undecided. It does not guarantee a pickup.

The slide kick and the jump kick have different gravity. In the table, all rates measure Z travel in game units per update.

* **At the rates in the first numeric column**, the last static launch must be at Y −2027 or above, a gain of at least **2,560**. The first whole triangles left by the calculator are 759 and 760, the top of the room. We have no demonstrated way onto them or through the roof to the star.
* **At the higher rates**, [ReturnBands](../proofs/ReturnBands.v) splits the triangles by height. Ordinary gravity requires 1,530 units for direct contact or 2,560 for the start of a fresh pound. For a slide kick the corresponding numbers are 1,148 and 1,440. For one ordinary butt-slide rebound they are 1,184.5 and 2,416.5. The [earlier whole-triangle test](../proofs/ReturnHeight.v) left 1125 and 1132 at 799. Neither of those first points survives the tighter check.

These bounds use a single final flight. They apply at every candidate launch regardless of how many earlier trips Mario made. An extra impulse, unusual landing, faster travel, a launch without local static support or an action that changes gravity needs separate analysis. The clean arc uses integral starting vertical velocity. From the deck or lower its pound case assumes at most +17 initial lift, since ordinary rollouts cannot pound. The one-bounce pound case assumes at least 30 updates. See [ReturnFlight](../proofs/ReturnFlight.v) and [NearFinish](../proofs/NearFinish.v) for the flight models.

### Why the math works

On any eligible triangle above deck level and below −2027, one of **4Y + Z ≤ −14836** or **2Y + Z ≤ −6700** holds throughout. Below −3788 and above deck level, **8Y + Z ≤ −32873** holds. Each inequality trades launch height against remaining distance. The deck and lower supports have a separate vertical check.

For example, near the star a direct touch needs 8Y + Z strictly above −28947. The third inequality therefore requires an increase greater than 3926. After the two allowances, Mario still needs more than 3760. The ordinary arc at rate 234 can supply at most 3750. The one-bounce bound at rate 192 gives at most 3736. Rocq checks the capped gravity tails too, so waiting longer does not evade those rates.

[HillRoute](../proofs/HillRoute.v) allows arbitrarily many retreats on **either** wall under the [documented speed, wall response and support assumptions](climb-barrier.md). It caps measured height at Y −3877.9145, or **709.0855** above the room. The earlier proof already separated that family from launches at 799. With the new thresholds even a static projection two units above the measurement leaves at least 436.9145 to find.

## Four prepared returns from +799

[Other movement techniques and the controller-only comparison](rollout-height.md) cover 28 further trials, including the stair punch that reaches the required height too far from the star. The separate controller replay repeats the backward rollout without a supplied start.

**All four reached the horizontal target. None collected the exposed star.** The extra uphill height was gone by the time Mario reached the deck. He rolled out from Y −4484 and rose 128 units to −4356. His feet reached +231 above the room when he needed +262. Pressing Z on the next update left him in the rollout in all four trials.

We replayed the JP window entry and broke the box at sample 4245 with A held throughout. Each trial then moved Mario once, keeping his recorded action, speed, facing and slide velocity. The west point was (−6596.25, −3788, −3462.25) on road floor 1416. The east point was (−5519.25, −3788, −3435.25) on 1427. We set the supporting floor and cached height along with the position. The camera, star and subsequent movements ran normally. The two climbing samples come from wall contacts **before** the records, with slide velocity still pointing uphill.

| Wall and motion | Source sample | Action | Forward speed | Stored slide speed | Highest gain after placement | XZ distance at rollout apex |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| West peak | 7111 | Stomach slide | +1.657 | 1.657 | 799.000 | 0.284 |
| East peak | 6704 | Butt slide | −1.458 | 1.458 | 799.000 | 1.036 |
| West climbing | 7108 | Stomach slide | +2.593 | 4.000 | 799.475 | 1.775 |
| East climbing | 6698 | Butt slide | +2.815 | 4.000 | 799.121 | 0.501 |

Stored slide speed is the magnitude of the two slide velocity components. Wall contact can leave that magnitude different from the signed forward speed. Both west runs use a forward rollout. On the east, Mario first comes within about 152 units of the star, heads back toward the finish line, dives and slides backward into a backward rollout. The stick and button timings were tuned separately for each pass.

These road descents test what happens with the motion from the climb. They do not supply a fast flight. The 799 figure above came from keeping whole triangles. On 1125 and 1132, **at exactly Y −3788** the farthest downhill vertex on that slice has Z −2797. Even there, 8Y + Z is only −33101, inside the −32873 exclusion for the listed flight assumptions. The first height of a surviving triangle need not itself work. Other actions or faster travel remain open. The controller climb records are unchanged.

Run `python3 -B instrumentation/fast-reset/return_799.py` in the JP calculator environment with the same verified controller export as the climbs. It checks the active star, A history and results, and writes inputs and measurements under `build/pss-tyler/height799/` at the workspace root. The inputs require the one relocation. The four emulator captures matched the calculator for position, signed speed, facing and action from sample 34 through the final recorded update of each trial.

The local `PSS-799.mp4` has four chapters in table order. Individual clips are `PSS-West-Peak.mp4`, `PSS-East-Peak.mp4`, `PSS-West-Uphill.mp4` and `PSS-East-Uphill.mp4`. They show the end of the original climb, then the prepared return. The opening turn and the star pass are slowed down. The lower gauge holds the best pass while live height continues above it. The east camera briefly loses sight of the star during the backward rollout.

## How high did the controllers get?

Looking uphill toward decreasing Z, the west wall is on the left and the east wall on the right. The runs start at the ordinary PSS window warp, keep A down and break the box at 4245. No midcourse movement was supplied.

| Wall | Peak sample | Y | Gain over room | Still short of 799 |
| --- | ---: | ---: | ---: | ---: |
| West, left | 7111 and 7099 | −3906.934082 | 680.065918 | 118.934082 |
| East, right | 6704 | −3940.995850 | 646.004150 | 152.995850 |

[One-stick check](../instrumentation/fast-reset/crest_sticks.py) varies all 65,536 signed raw pairs at each final reflection. Each test caches the actual prefix, changes just that stick with A held, then replays four fixed pads. The cache comes from redoing the window entry. No file of prepared states is used.

| Poll varied | Equal peak | Lower peak | Higher peak |
| --- | ---: | ---: | ---: |
| 6701 on east 1067 | 9,870 | 55,666 | 0 |
| 7109 on west 1130 | 6,175 | 59,361 | 0 |

All ties have position and velocity inside the corresponding release ranges. That check alone does not certify every hypothesis of the motion model.

### What would an immediate bounce from each peak require?

The extra clock check uses only height and distance. It gives the flight the benefit of rounding the west start to Y −3906 and Z −2678, and the east start to Y −3940 and Z −2620. Those are outer bounds on the actual measurements. No state was created at those rounded coordinates.

| Immediate one-bounce goal | Latest possible update | Required average of actual Z displacement |
| --- | ---: | ---: |
| Direct contact from west | 35 | >238 |
| Direct contact from east | 34 | >243 |
| Ready to pound from west | 38 | >219 |
| Ready to pound from east | 37 | >223 |

These figures count **all** net Z travel, including corrections. At either west peak, for example, the star's near edge is over 8,331 Z units away. The 192 test at 35 updates allows just 6,870. The stricter clock comes from the one-bounce vertical bound **final Y ≤ launch Y + 869 − 36 × updates**, including the two units of slack. It leaves the horizontal speed unrestricted. Reaching those averages would still require a way to launch, land on the right floor for the bounce and get the right action and X coordinate. A later takeoff after coming down the slide has different starting conditions.

### What changes if the stick keeps changing?

[EastRange](../proofs/EastRange.v) covers X from −5872.300 to −5872.150, Z from −2615.300 to −2615.000, stored X velocity from −1.190 to −1.125 and stored Z velocity from −3.839 to −3.800. From there, the player may vary the stick on all four following ordinary movements. Each poll can use the slope from either 1409 or 1412. The proof checks the signed integer cell and the binary32 floor on both. **Y cannot beat −3940.995850** within that window, and stored Z velocity has turned downhill by the fourth movement.

[WestRange](../proofs/WestRange.v) starts one step earlier on 1408. On the modeled crossing of the seam into 1406 it uses the distance to wall 1130 and the triangle lookup to bound the release. It allows the [western rhythm](west-rhythm.md) with facing offsets 1 through 285 and a speed-four reflection. Its steering calculation keeps the link between lateral stick and friction. **Y cannot beat −3906.934082** through four ordinary movements on 1406 in this family. The calculation keeps Z at or above −2678.999, at least 0.001 unit shy of the next higher Z cell. By the fourth movement, stored Z velocity is downhill. Both controller histories meet the geometric seam test.

These are short proofs about specific ways through each bend. The broader bound allows repeated retreats, with different assumptions. There is no proof that every legal attempt must enter these ranges. The most useful way to improve the records would be to change which floor or action Mario has at the crest, or reach a different last wall contact before these windows. The [button scan](kick-climb.md#can-another-button-interrupt-the-kick) also rules out an immediate switch at sample 4474 in the stair route for every stick and all combinations of A, B, Z and C-up. An earlier action change or a separate interaction would be needed there.

### Reproduce

From the PSS proof directory, run the following with the existing JP calculator environment and the [verified controller export](climb-height.md), then the project pipeline in Ubuntu. The static mesh is the usual calculator input.

```sh
node instrumentation/fast-reset/t11_static.js
python3 -B instrumentation/fast-reset/return_planes.py
python3 -B instrumentation/fast-reset/kick_climb.py
python3 -B instrumentation/fast-reset/kick_buttons.py
python3 -B instrumentation/fast-reset/crest_sticks.py
OCAMLRUNPARAM=o=12,i=1048576 bash pipeline/discipline-check.sh \
  --build-timeout 600 --assumption-timeout 540 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.ReturnHeight return_height_checked \
  PSS.Proofs.EastRange east_range_checked \
  PSS.Proofs.WestRange west_range_checked
```
