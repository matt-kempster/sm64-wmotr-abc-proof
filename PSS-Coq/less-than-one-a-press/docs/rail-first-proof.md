# Which floors can give Mario his first bounce?

**Floors 1514 and 1516 can supply the first bounce. Floors 1506 and
1509 send a descending Mario into a grounded slide instead.** That makes
1506 and 1509 sensible places to look for the intermediate landing on
the [way to nim’s second reset on 1033](rail-link.md). It leaves the
flight between the two contacts to be checked.

In a fresh airborne butt slide, the landing code tests whether the
vertical velocity is negative. It then reads the vertical component of
the selected floor’s unit normal. The required minimum is about
0.984808. A flatter surface has a larger value.

| Decision on a fresh descent | Floors among the 27 checked |
| --- | --- |
| Bounce | 1039, 1040, 1173, 1174, 1476, 1499, 1502, 1507, 1508, 1512, 1513, 1514, 1516, 1517, 1518 |
| Select grounded butt slide | 1032, 1033, 1500, 1501, 1503, 1504, 1505, 1506, 1509, 1510, 1511, 1515 |

On a bounce Mario gets **half his downward speed back as upward
speed**. For example, a vertical velocity of −12 at this test becomes
+6. The game sets the bounce flag to one. The air timer, facing,
slide yaw, horizontal velocity components, forward speed and stored
slide components keep their values through both writes. A bounce alone
does not renew airborne steering.

## What the proof covers

[RailFirst.v](../proofs/RailFirst.v) extracts the landing decision in
the generated JP and US versions of `act_butt_slide_air`. Rocq checks
all 27 faces against each collision initializer and connects their
normal comparisons to the execution of that decision.

* On an accepted slope, the Clight execution reads `vel[1]` again,
  negates it and divides by 2 in binary32. It writes the result and then
  writes `actionState = 1`. The proof checks the resulting memory.
* On a rejected slope, the proof runs the tests and steps to the
  grounded action call. It stops before executing the callee.
* [RailRepeat.v](../proofs/RailRepeat.v) separately handles the case
  where the bounce has already been spent.

The result assumes the indicated field layouts and memory accesses,
a fresh action state, a descending velocity **at the landing decision**
and a selected surface with the stated normal. Computing the normal
uses the project's correctly rounded square-root assumption. The proof
does not establish which surface the air step selects, how much time
has elapsed or whether any controller history reaches a listed face.

The PSS capstone includes `rail_first_checked`. Run the joint audit from
the PSS proof directory in Ubuntu.

```bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.RailFirst rail_first_checked PSS.Proofs.RailSeven rail_seven_checked
```
