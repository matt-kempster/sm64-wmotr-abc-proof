# Can a 1516 landing restore the bounce?

**Yes, if Mario has already used the first bounce and completes the
grounded slide into a new airborne butt slide.** The second flight can
bounce again. Whether one controller history can put the two flights
together is still open.

| When Mario reaches 1516 | What the landing handler does |
| --- | --- |
| Descending with a fresh bounce | The slope qualifies. Mario bounces, and the game marks that bounce as used. |
| Bounce already used | Mario skips the slope test and reaches the call for grounded butt slide. |
| Descending again after a successful ground-to-air reset | The fresh-bounce rule applies again, using the floor under this new landing. |

For the two flights under study, the difference matters. A fresh
downward arrival on 1516 cannot count the same contact as both a
rebound and a grounded landing.

## Where can he take off?

The [earlier ground-step proof](relaunch.md) already restricts one
possibility. If 1516 is the **last supporting floor**, and Mario starts
the departing quarter at its calculated height, no ordinary static
floor within 200 truncated units on both X and Z gives the required
drop. Floor 1516 is mesh index 833 in the blocked range 721–835 of
[Relaunch.v](../proofs/Relaunch.v). The 200 here measures displacement,
independent of Mario’s speed.

Mario could still cross another support before leaving, move farther
on either axis, retain a different height after a push or go over a
death plane. A death plane can supply a very low floor. A missing
floor stops the ground step.

## What happens to speed?

In the generated slide-angle update the game writes zero to vertical
velocity. If that zero reaches the final action change, Mario cannot
bring positive lift or downward speed from the old flight into this
reset. The action setter writes airborne butt slide, argument zero,
bounce state zero and timer zero. Those four writes preserve the
velocity components, forward speed, stored slide components, facing
and stored slide yaw present **at the setter**. Speed and heading can
change earlier in the slide.

At the next descending landing, if the new bounce state has survived,
the selected slope decides the outcome. A qualifying slope gives back
half the downward speed as upward speed. See the [27 checked
floors](rail-first-proof.md) and the [ground departure test](rail-edge-proof.md).

## Proof boundary

[Rail1516.v](../proofs/Rail1516.v) checks the JP and US generated code.
It executes the spent landing decision, the vertical speed assignment
in `update_sliding_angle` and the last four stores and return in
`set_mario_action`. It uses the resulting state in the next landing
test from [RailFirst.v](../proofs/RailFirst.v).

The proof requires the specified layouts, readable fields and writable
slots. Two gaps are explicit. The ground movement must reach the
setter with the stated action, argument and unchanged vertical speed.
The next flight must reach the landing handler with the same bounce
state. The proof does not establish the ground drop, next floor,
flight duration, steering inputs or pickup. Those are separate
questions for the [trajectory search](rail-first.md).

The selected audit passed with 243 of 243 modules linked, six permitted foundations for each theorem and no proof holes. The audit checks the proof files and their integration. The calculator runs separately.

Run the selected audit from the PSS proof directory in Ubuntu.

```bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Rail1516 rail1516_checked
```
