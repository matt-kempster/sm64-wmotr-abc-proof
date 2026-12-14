# Steering away from the 982 edge after a sideways return

**An ordinary westward return with at least 8.45 units of sideways speed limits the next eastward departure to a speed magnitude below 400.52.** That would cost speed compared with the recorded 401.120728. The [Rocq calculation](../../proofs/Oblique982.v) allows any input history satisfying the conditions below.

On the east charge, Mario slides east (+X) off 982 and lands westward (−X) back on the same rail, all at Z = −1828. Wall 768 holds Z fixed. Extra westward velocity adds to the speed on landing. To fly off the same edge again, Mario must steer east. The same stick direction that turns the slide also determines how much speed the ground update preserves. On the usual line this steering cost exceeds the extra speed bought by returning sideways.

## Theorem and scope

The theorem `Oblique982.cost` covers one update at a time. It extends the [release calculation](../../docs/charging-limit.md). It requires all of the following.

- A finite landing velocity with X between −28 and 0, nonnegative Z, and the ordinary unmodified radius-50 air query against the lower front plane from Z = −1828. This allows up to 400.000244140625 inward Z.
- The ordinary very slippery ground slide on 982. Its pre-turn speed and the speed before renormalization are at least 300. Both rotated components are finite and each has absolute value at most 512. The Z component after rotation can be arbitrary within the stated restrictions.
- The normalized stick magnitude from intendedMag / 32 is finite and in [0, 1]. The steering sine and cosine are finite and their squared sum is at most 1.0001, as on the backward branch with no forward factor adjustment. The same squared-length bound applies to the slope terms. The slope sine is nonpositive. The loss factor is finite and in [0, 1].
- The computed X velocity after slope acceleration and loss is positive, as needed to slide off the east edge without other assistance.

The release magnitude is below **401.126** throughout this domain and below **400.52** when X ≤ −8.45. The [1042 travel proof](../../docs/transport-1042.md#how-different-would-the-last-return-on-982-have-to-be) independently requires a release above 401.214 and sideways magnitude above 8.45 for the known exit, under its rear flight, ordered section, unit loss and zero excess travel conditions. Those conditions and this slide therefore cannot supply that exit together. Changing earlier cycles while keeping this final mechanism cannot close that gap.

Other exits remain open, including different walls, a return not governed by this front plane, and directions that need no immediate reversal to positive X. Other motion after the release, or a cheaper target at 1042, also needs separate analysis.

## How the calculation works

The US and JP generated Clight checks locate the horizontal turn and the very slippery loss expression in `update_sliding`. The earlier proof checks the renormalization, acceleration and final speed expression. The arithmetic proof keeps the binary32 operations in their source order and accounts for rounding. As elsewhere in this project, expression checks and conditional arithmetic do not by themselves prove execution of an entire game action.

Let t be the steering sine and x the signed air-return X component. The following intermediate inequalities include rounding allowances.

- The positive eastward departure requires x² ≤ 400.5 t² + 0.09.
- The old speed is at most 400.0007 + 0.501 t².
- The factor applied to the velocity is at most 1.0000015 − 0.01 t².
- The length of the resulting horizontal components is at most 401.125 − 3.5 t² before the final rounded speed calculation. At x ≤ −8.45, t² must be at least 0.178.

## Controller check

The [JP verifier](verify.py) replays the [normal 982 charge](../east-charge/README.md) with A released, using Kieran’s opening. All 1,334 air returns have negative X velocity and land on 982. The ground departures have positive X velocity. Every push during these cycles comes from wall 768. The verifier checks the stick and slope assumptions on each of the 372 returns with old speed at least 300, then reproduces both outgoing horizontal components and signed speed exactly. These departures fall on even samples 2842 through 3584. The largest sideways magnitude among those air returns is 0.601363.

Run with the [guide's PowerShell variables](../../docs/guide.md).

```powershell
& $python -B "$pss/instrumentation/oblique-limit/verify.py" $movie
```

nim identified T11. Kieran made the high-speed and T11 recordings.
