# When can a grounded slide leave the road?

In the [two-flight approach to nim’s 1033 reset](rail-chain.md), Mario
needs a speed gain and a drop during the same grounded update. The slope
that accelerates him belongs to the floor selected for the slide. The
drop test asks about the floor under his **next** position. These can
be different triangles. The calculator must connect them by movement
from the same landing.

[RailEdge.v](../proofs/RailEdge.v) checks which branch the JP and US
versions of `perform_ground_quarter_step` select after the floor and ceiling
queries. Let `y` be the proposed height, `h` the returned floor height and
`c` the ceiling height. Each addition rounds to binary32 before comparison.

| First applicable condition | Next statement reached |
| --- | --- |
| The floor pointer is null | Stop at `return 2` |
| `y > h + 100` is false | Continue to the grounded checks |
| `y + 160 >= c` is true | Stop at `return 2` |
| Otherwise | Begin the position copy on the takeoff branch |

A drop of exactly 100 therefore fails when the rounded threshold equals
Mario’s height. An empty floor query also fails. Enough room overhead
must remain for the same height that passed the drop test.

## What Rocq checks

`rail_edge_checked` is part of [the PSS boundary](../proofs/MainTheorem.v).
It matches the generated function bodies after six initial statements
and executes the guards with CompCert Clight small steps. The non-null
case assumes a valid floor pointer, a read of `ACT_BUTT_SLIDE`, a
readable `nextPos[1]` and the two height temporaries. The shell exception
is skipped for this action. Both height reads use the same memory.

The proof ends at the statements in the table. It does not execute the
floor search, the position copy or subsequent writes. It does not prove
that the calculator encloses every trajectory or that a controller can
reach any particular landing. [RailRepeat.v](../proofs/RailRepeat.v)
covers the earlier airborne landing decision separately.

Run the selected audit from the PSS proof directory in Ubuntu.

```bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.RailEdge rail_edge_checked
```
