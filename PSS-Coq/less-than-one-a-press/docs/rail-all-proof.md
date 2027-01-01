# How much speed does a two-flight approach need?

**[The cheaper flight from 1033](t11-low-flight.md)** The new `RailAll.feed_ok` bound counts just one ground turn before the landing. At yaw −13863, group 33 can arrive with at most +293.410 in 16 airborne movements and group 35 with at most +293.453 in 21. The time limits come from the static collision search.

**[Group 33 timing result](rail-drop.md#how-long-would-mario-need)** For the 1509 starts at yaw −10415 to −10269 with a launch ceiling of +292.538, the updated `RailAll.boundary` includes the minimum air time needed for both target windows. It applies to both tables, including wrapped final headings. Assuming at most +3.322 on the middle slide, the wide target takes at least 33 air updates. With at most +3.063 it takes 34. The calculator checks which slope allowances apply.

The more of the stick movement Mario spends turning toward 1033,
the less he can spend accelerating. He can run out of speed even
when he has enough time to turn.

[RailAll.v](../proofs/RailAll.v) gives the following necessary limits
for the wide target of at least **+300.500** speed and facing **−13810
± 512**. Measure the shortest circular difference from −13810 immediately
before the first ground turn. Estimate the highest possible launch speed
**after** that ground turn and round it upward to three decimal places.
If this ceiling falls below the table value, the ordinary two-flight
approach fails. These values are necessary limits on the ceiling.
They do not establish a minimum achievable launch speed.

| Starting yaw difference | Launch ceiling must reach at least |
| --- | ---: |
| Any | +280.819 |
| 5,000 or more | +281.373 |
| 10,000 or more | +284.252 |
| 15,000 or more | +289.838 |
| 20,000 or more | +298.757 |
| 25,000 or more | +312.519 |
| 30,000 or more | +336.533 |
| More than 32,316 | Insufficient turning time at any speed in the model |

For example, a launch ceiling of +297.616 is insufficient from a
heading 20,000 yaw units away. Bringing the start closer to the
target could change that result. Passing this table does not show
that a landing, a rebound or a pickup is possible.

## What the bound grants Mario

* Each flight gets up to 30 airborne butt-slide updates. The proof
  allows extra forward input on any unused updates when calculating
  the upper bound.
* The initial and intermediate ground turns can each change facing
  by up to 512 yaw units. Only the intermediate slide gets a separate
  speed allowance, up to +10.500. The initial slide is included in the
  launch ceiling.
* Each air movement uses [RorySteering.tick](../proofs/RorySteering.v),
  with a finite incoming speed from +36 to +512, a legal table lookup,
  a finite normalized stick magnitude from zero to one and up to 1.01
  yaw units of rounding error. Ordinary position pushes are free. Extra actions
  that alter facing or speed outside those laws require a different test.
* Geometry and height place no restrictions in this calculation.
  The proof does not derive the ground allowances, the duration limits
  or the launch ceilings from controller histories.

## How to apply the stronger test

The proof reuses [RailTurn.v](../proofs/RailTurn.v) and the JP and US
trigonometric table checks. It adds the absolute lateral contribution
of each input. Opposite turns on the two legs still cost speed even if
the final facing is unchanged. If a waypoint is known, the sum of
the absolute air turns on the two legs can replace the weaker end-to-end
requirement.

Let `N` bound the total air updates and `k` be a lower bound on the
sum of the absolute facing changes on the two flights. For this table,
`N = 60` and `k = max(0, starting difference − 512 − 1024)`. The first
deduction gives Mario the full target width on his side and the second
gives him both ground turns.

The [calculator](../instrumentation/fast-reset/rail1033_ground.cpp)
uses integer arithmetic for the forward allowance. For a feasible
trajectory, `k ≤ 513 N` and `D ≥ 0`. Any nonnegative integer `h`
satisfying the last inequality is a safe upper allowance.

```text
B = 51200
A = max(0, 100 k − 101 N)
D = 1000001 N² B² − 1000000 A²
4 h² B² ≥ 9 D
```

In thousandths, a launch bound `U` and a ground gain bound `G` then
give a final speed at most `U + G − 1347 N + h`. Rocq proves this
inequality for any values meeting the premises. It does not verify
the implementation of the calculator or individual input records.

## Verification

The group 33 extension is part of `rail_all_checked`, which the PSS main theorem uses. The [new audit command](rail-drop.md#proof-check) includes the ground departure and both remote sliding checks. The earlier audit below covered the initial steering bound.

The original selected audit passed using Coq 8.16.1 and CompCert 3.15 in the
`sm64-item-proof` switch. All 244 modules were connected to
`MainTheorem`. The assumption checks listed four permitted foundations
for `rail_all_checked` and six for `pss_speed_boundary`. The build,
proof-hole and link checks passed. The audit log is in
`build/audit/20270101-052747-tf4qeo6z/` on this machine.

Run the selected audit from the PSS proof directory in Ubuntu.

```bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.RailAll rail_all_checked
```
