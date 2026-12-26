# How much speed can a return spend?

Imagine Mario leaves the lower rail with 401.530 speed. That is already more generous than the verified limit for either ordinary charge with at most ten units of sideways speed at the preceding air return. Take away 96 and Mario has 305.530 left. Even the cheaper contacts in the comparison below still need at least 305.95.

**This excludes any wall order with that much net loss between those endpoints.** It does not say that 96 walls or 96 controller samples cost 96 speed. Add back every gain before comparing. The same reasoning works with A already held and with A released when the motion satisfies the same conditions.

## What the new result uses

[MainTheorem.v](../../proofs/MainTheorem.v) includes `T11Cost.checked` in `pss_speed_boundary`. It combines existing bounds on the generated JP and US direction tables, wall geometry and charge calculations. The sources and destination checks must apply to the same candidate. The proof does not infer the route from a movie or decide the action that a controller can select.

* For the charge, check [the ordinary reset and release conditions](../charging-limit.md) in [ChargeLimit.v](../../proofs/ChargeLimit.v). With sideways magnitude at most ten, east is below 401.250 and west below 401.530. With at most one, east is below 401.126.
* For the signed-speed calculation, use X ≥ 993 and Z ≤ −5614, finite positions, the bounded speed and a direction from the game's table. The [direct wall test](../../proofs/T11Facing.v) must hold for the computed components. Merely contacting the pair already needs at least 305.95. If the correction must leave X ≥ 919 the bound is at least 306.04. Neither rounded-down number replaces the [sharper clear-start values](../t11-minimum.md).
* For a slide, use [the closed floor 1510 start](../../proofs/T11Floor.v), two components within the small-speed bounds and [the direct paired correction](../../proofs/T11Sharp.v) with final X ≥ 919. Its displayed magnitude is at least 305.98638916015625. This includes seam starts. Other floors or a different wall test are separate cases.

## Which candidate to discard

| Given conditions | Exclusion at these launches |
| --- | --- |
| Ordinary east or west release, sideways magnitude ≤ 10 | A net loss ≥ 96 from release |
| Chute speed magnitude ≤ 376.784 | A net loss ≥ 71 from the chute |
| Same ordinary charge and the [rear-turn ceiling](../../proofs/Transport1042.v) | A further loss from that ceiling of at least 71 east or 72 west |
| [19 air and 20 walking costs](../../proofs/Before1190.v) after the ordinary release | 58 or more additional unit losses |
| Same schedule, east, sideways magnitude ≤ 1 and corrected facing-table exit | 57 or more additional unit losses |

In the schedule, the air allowance costs at least 19 × 0.849 and the walk at least 20 × 1.099. Together those cost 38.111. Subtract another 57 from the narrow east ceiling and less than 306.015 remains. The facing-based exit fails. The slide minimum alone leaves a sliver of room. That is a reason to check which action the game actually runs.

For the chute comparison, if every subsequent movement loses at least one unit, at most 71 movements fit including the first one. The horizontal path then measures at most 71 × (376.784 − 35) = 24,266.664 plus the separately counted excess movement. Use nonnegative extra allowances for wall pushes and rounding as specified by [the transport relation](../transport-1042.md). The first movement counts toward distance before the first loss.

The project audit checked the capstone with 61 integrated modules and six allowed foundations. A full proof of impossibility would still need to establish which launches cover all gameplay, how the charges are entered, what the controller can do in between and whether the other box approaches work.
