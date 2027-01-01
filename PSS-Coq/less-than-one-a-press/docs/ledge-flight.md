# Can either climb turn into an airborne rail grab?

**I found no controller-only grab.** The east climb has good places to put Mario’s hands. The missing action is a fall that lets him reach out. On the west, even the hand positions are a problem on the two recorded climbs. A last-second stick change on either line is a poor bet.

Start at the JP window warp with A already held. Break the box and return from the room floor at Y −4587, with the star still there. These checks use the [controller histories](ledge-histories.md), the level calculator and Rocq. No prepared state enters the search. No replay added a fresh A press.

## Which part failed?

| Looking backward | What remains |
| --- | --- |
| Can Mario catch the lip? | The [277 cuboids](../instrumentation/fast-reset/ledge_cells.csv) cover possible contacts on east 981–984 and west 1125, 1131–1133, with their subdivisions and predecessor tests at radius 26. They are outer bounds. |
| Can he arrive during an ordinary fall? | [Rocq](../proofs/LedgeFlight.v) limits the flight to 45 quarters, and much less over the road, under the height and travel limits below. |
| Can he start the fall with a ground step off the road? | The [calculator](ledge-cells.md) eliminates both walls at 38 cells per axis on each of the last two moves. Widening to 50 still requires more than 45.35 units of actual horizontal movement on the drop. |
| Can he fall some other way? | A [timer change](ledge-departure.md) over the road needs substantial travel or descent. A launch from a different action, an earlier airborne approach or polling over a death plane remains open. |
| Did any recorded climb do it? | All 2,812 near-rail samples were grounded. Three [earlier approaches](ledge-lead.md) fit conditional freefall calculations. Their controller inputs leave Mario sliding on 1404. |

A grab would still have to lead to a climb onto a usable rail, a charge and a return to the waiting star. The [height records](climb-cuboids.md) stay at **680.065918 west** and **646.004150 east**. The common 709.0855 ceiling only covers the stated road model. Neither a universal maximum nor a minimum successful return height follows from these tests.

## What the proof buys us

The JP and US theorem `ledge_flight_checked` is included in `pss_speed_boundary`. It checks the rail list against the generated level data, uses integer floor queries passing the triangle tests and compares the returned binary32 heights. It reuses the source checks for the ledge and timer conditions. A passing triangle need not win the game’s floor search. Allowing more triangles gives necessary conditions.

Use the last static nonrail support at Y ≤ −3877.9145. Count k airborne quarters from the first freefall movement through the grab. With n complete updates and q quarters of the next one, k = 4n + q and q runs from 1 to 4. Allow feet up to 0.2 above a fall from rest. The modeled loss is 2n(n−1) + nq until terminal velocity, then the bound even forgives the incomplete last update. The ordinary grab must pass the rise over 100 and the floor lookup at feet Y + 160. The latter limits the lip to at most 239.03 above Mario, including rounding.

Allow each corrected foot coordinate at the grab to differ from that last support by at most **8k + 40 cells**, and allow another 61 cells per axis between the feet and the shifted hand probe. These are net travel limits and include any wall pushes. For example, a 38-cell departure leaves two cells of rounding allowance before counting the airborne travel. They are hypotheses, not a measured speed limit.

| Condition on the grab | Left, foot X ≤ −6450 | Right |
| --- | ---: | ---: |
| Any foot floor, including a death plane | 45 quarters | 45 quarters |
| Feet above a live static floor | 20 | 23 |
| Also no net downhill Z movement since support | 8 | 13 |
| Instead, above a live floor with tighter travel ≤ 4k + 10 per axis | 12 | 13 |

At k = 45 the grab is at most **400 cells** from the last support. The calculator covers 424 at radius 38 and 412 at radius 50. This is how the two tests fit together. The proof bounds the travel window. The separate calculator checks which earlier supports and drops fit inside the scanned region. If the endpoints already fit, the empty ground-history result at 38 needs no flight model.

There is also a separate proof for changing from a timed slide into freefall over a live static floor. Take Z at the timer’s floor query and at the later **hand** query. Let H be the height lost between the poll and the grab. The two strict height tests require

```text
H + 0.095 × (Zpoll − Zhand) > 392.
```

Thus a loss of at most 76, 304 or 380 needs at least **3,321**, **921** or **121** cells of net uphill progress, respectively. This test uses no 709.0855 ceiling. It does require a live polled floor. A death-plane query is a different case.

## If the climb ceiling were wrong

I loosened both earlier supports to **850 units above the room** (Y −3737). This avoids using the disputed ceiling to test whether a drop can beat it. Use two ordinary grounded wall calls per move as described in [the full scan](ledge-cells.md), with Mario’s feet at the returned floor height on each of the two supports. The second move must take Mario over a floor more than 100 below him. This leaves the question of which action the drop actually starts for later.

| Maximum integer change per axis on each ground move | Lowest west support gain left by the filter | Lowest east support gain left by the filter |
| --- | ---: | ---: |
| 26 | 841.86962890625 | 838.432373046875 |
| 38 | 743.6337890625 | 735.459716796875 |
| Best continuous controller climb | 680.065918 | 646.004150 |
| Shortfall at 38, rounded | 63.568 | 89.456 |

At 38 the low endpoints are **Y −3843.3662109375 west** and **Y −3851.540283203125 east**. They come from lower edges of permissible height ranges. No one has landed there through this calculation. The result can be stated without an initial belief about either maximum. Any climb lower than the indicated threshold also stays below 850, so this particular exit cannot be its way onto the rail.

The grab must stay local. Count up to 424 cells per axis from the last support to the corrected feet. At 38, the west drop X range is [−6767, −6564], the east range [−5723, −5391]. Even adding 38 to 424 cannot connect a drop on one side with a grip on the other. The west grip feet are in [−7021, −6515] and the east feet in [−5898, −5549]. The raised-height test makes its own distance assumption. The 45-quarter proof only applies under its original height condition.

## How big a drop step would actually be needed?

Return to the two supports at or below Y −3877.9145. Allow the same square radius on each of the two moves. Radius 38 leaves nothing. At 39, matching each last support to the specific possible drop cells at its own height leaves [56 pairs](../instrumentation/fast-reset/ledge_support39.csv) from 29 east supports to 30 drop cells. Every pair moves **+39 in X and +37 to +39 in Z**. They all require a previous height at least 701.665771484375 above the room. Even the west climb would need another 21.60 units to reach that altitude.

An integer change of 39 in this part of the level means more than 38 units of actual travel, since a negative cell i spans (i−1, i]. So even the friendliest diagonal here costs more than √(38² + 36²), or **52.345**. Enlarging the search to 50 cells per axis does admit less diagonal pairs.

| Radius | West pairs | East pairs | Lowest squared-distance bound over both sides |
| --- | ---: | ---: | ---: |
| 39 | 0 | 56 | 2,740 |
| 40 | 4 | 495 | 2,545 |
| 45 | 743 | 26,827 | 2,057 |
| 46 | 1,350 | 42,355 | 2,057 |
| 50 | 172,115 | 217,442 | 2,057 |

At radius 50 count up to 412 cells between last support and grab. **The corrected drop step must exceed 45.354 units east or 46 west.** Restrict the last support to the height of the west record or below, and the lower bound rises to **strictly over 46 on either side** (squared bound 2,116). These are displacements from actual support to drop in a single ground quarter, including wall pushes. Multiplying by four does not give a required speed. A correcting wall can move Mario independently of what the speed display says. Passing pairs are overestimates, since the filter allows incompatible wall inputs and support intervals to coexist.

## Can a shorter intended move use a wall push?

The [moving-quarter calculation](../instrumentation/fast-reset/ledge_move.py) keeps the two earlier supports under the conditional 709.0855 ceiling. Keep the 50-cell limit on each corrected move and allow 412 cells from the last support to the grab. Now put a second limit on the **intended** drop position measured from the last support, before either wall call. Test radius 24 at height 30, then radius 50 at height 60. The second query must start at a cell the first could have produced. As with the poll, this allows every fractional position within the intermediate cell.

The first nonempty radius in this test is **40 west and 42 east**. A radius is a limit on each integer coordinate, including any shift from an earlier geometry poll since the last floor snap. It is neither a required speed nor a controller demonstration.

| Intended radius | Intended cells | West drop cells | East drop cells |
| ---: | ---: | ---: | ---: |
| 26 | 101,609 | 0 | 0 |
| 38 | 167,014 | 0 | 0 |
| 39 | 172,890 | 0 | 0 |
| 40 | 178,844 | 3 | 0 |
| 41 | 184,878 | 14 | 0 |
| 42 | 190,992 | 30 | 89 |
| 43 | 197,185 | 45 | 263 |
| 44 | 203,319 | 59 | 355 |
| 45 | 209,521 | 76 | 385 |
| 46 | 215,789 | 92 | 419 |
| 47 | 222,123 | 211 | 489 |
| 48 | 228,527 | 428 | 597 |
| 49 | 235,003 | 978 | 760 |
| 50 | 241,470 | 1,590 | 1,043 |

These are distinct drop cells. Mario still needs a single consistent path through the earlier supports, the right action to start a fall and a flight into a grip. The calculator allows an entire interval of support heights from all neighbors of each intended cell. The closest pair in each comparison can be different, so only an empty result rules out a family.

## Could the wall check before Mario moves supply the drop?

**The calculator also rejects a drop during the start-of-update geometry check.** Give both supports 850 units of climb and allow up to 50 cells per axis on each move, with a grab within 412 of the last support. Keep the same static, ordinary support and wall assumptions. This test covers both possible wall orders on the way to the last support.

The distinction is timing. In `mario.c`, `update_mario_geometry_inputs` checks for walls at a height of 60 with a radius of 50, then at a height of 30 with a radius of 24. It then checks for a floor over 100 below Mario. An ordinary moving quarter does the wall calls in reverse. At the start of an update Mario has no movement input **between** those calls. The [poll calculator](../instrumentation/fast-reset/ledge_poll.py) requires the first call to start at the last support and the second to start in the output cell of the first. It lets the fractions within that cell vary freely, keeps the Y ranges connected and gives each pass its own radius.

In a first, deliberately broad check after an ordinary ground snap under the 709.0855 ceiling, 111 support/drop pairs survived. That check let the smaller probe consider contacts all the way out to the larger radius. Requiring the second pass to meet the actual radius-24 plane condition leaves none. At 850, even allowing both orders before the poll, 62,620 earlier supports and 185,942 intermediate possibilities leave just one cell pair before the last check. Its initial and final cells are identical. The old support passes at its own height. Any floor over 100 below it that came earlier in the same static search order would have passed on the original lookup too. It cannot suddenly replace the old support. **Zero pairs remain.**

This concerns the off-floor test itself. A display-position fallback, a changed floor list, an earlier Y that came from a different position or a subsequent ground step can behave differently. The ordinary slide handlers do not grant a ledge grab merely for setting the off-floor bit.

## What I would test next

Prioritize a different way to enter freefall on the east retreat, before sample **6683 of `turn784_charged_gain`**. In the geometry calculation that approach can pass eight quarters without contact and then reach 982 with 0.117920 units of road clearance. Its actual first stick (−7, −79) keeps Mario in butt slide. I would work back from the action itself. A stomach slide can fall directly into ordinary freefall. A butt slide enters airborne butt slide, which cannot check for a ledge by itself. Test an earlier change to stomach slide together with an interrupted step or a launch outside the travel limits. Steering at the lip alone has already had a fair test.

## Reproduce

Run the [history export](ledge-histories.md), [earlier-fall comparison](ledge-lead.md), [action check](ledge-departure.md) and [full cell screen](ledge-cells.md) as documented there. The following additional commands run from the PSS project.

```sh
python -B instrumentation/fast-reset/ledge_cells.py --radius 39 --supports build/check-39.csv
python -B instrumentation/fast-reset/ledge_distance.py
python -B instrumentation/fast-reset/ledge_distance.py --high
python -B instrumentation/fast-reset/ledge_poll.py --ground
python -B instrumentation/fast-reset/ledge_poll.py --high
python -B instrumentation/fast-reset/ledge_move.py --move 26 38 39 40 41 42 43 44 45 46 47 48 49 50
OCAMLRUNPARAM=o=9,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.LedgeFlight ledge_flight_checked
```

The [distance calculator](../instrumentation/fast-reset/ledge_distance.py) verifies the 39-cell CSV against a fresh enumeration. It checks higher supports separately with `--high`. The script and tables are finite numerical evidence. The audit checks the separate flight and clearance implications, without certifying the Python geometry sweep or the controller histories.
