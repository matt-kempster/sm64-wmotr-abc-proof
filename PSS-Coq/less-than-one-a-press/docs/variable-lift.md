# Can extra vertical speed save the 1601 or 1606 rebound?

**No, with the existing landing times.** The [calculator](../instrumentation/fast-reset/lift41.md) rejected all 41 regions at all four possible first-contact quarters. It allowed a remote start with no recent support and any initial vertical velocity consistent with the later landing. It even let Mario steer freely after the bounce for this height test. An ordinary launch still needs more than 100 units of clearance over the floor. The largest upper bound among the scheduled cases that escaped an early landing was **30.24808**.

The JP demonstration of [remote sliding](remote-slide.md) shows why adding lift before the move does little. The grounded slide update sets vertical speed to zero before takeoff. In four [supplied-state runs](../instrumentation/fast-reset/remote19jp.md), changing the incoming vertical velocity from zero to −75 on 1088 or +37.5 on 1541 left five consecutive movement samples unchanged in each pair. Mario took off at +350.429016 and +358.672974 respectively, with vertical speed 0, then −4, then −8. These are local demonstrations with inherited A. Getting there from entry remains open.

## Why a downward start almost helps

To land on a rebound floor so early in flight, Mario needs to be high enough to leave the previous floor but low enough to touch the new one. Starting downward could do that. The problem comes on contact. The game converts the downward speed into an upward bounce. This holds Mario above floor 1541 when the plan needs him to touch it.

| Test on the 164 entries | Cases still open |
| --- | ---: |
| Require the original upward rebound velocity | 0 |
| Allow any upward or level launch, removing the 1541 deadline | 0 |
| Allow either sign, retaining the scheduled 1541 contact | 0 |
| Allow downward launches through −75 and remove both the rebound velocity and deadline requirements | 86 |

Of the scheduled cases, 63 force an earlier landing and 101 lack the required drop. The 86 relaxed intervals cover 25 regions. Even the easiest remaining downward start needs at least 30.981445 units of descent per update. The most permissive schedule allows only 1.430914. For [row 19](rebound19.md), which has a JP pickup from a supplied bounce, those figures are 39.2944 and 0.37195. These are conservative bounds across input intervals. None of the 86 is a confirmed flight.

## What Rocq establishes

[BounceLift.v](../proofs/BounceLift.v) checks the ordinary gravity branch in JP and US. In the model, each air update moves, subtracts four with a lower cap of −75, then on the first qualifying landing the game negates and halves the velocity. A launch at zero therefore bounces at +2 on update one, +4 on update two and +6 on update three.

For every finite binary32 launch velocity between −75 and +128, the proof gives the exact interval that yields each target. It proves monotonicity, checks both endpoints and their adjacent outside values, and uses bit equality for the computations. Decimal endpoints below are rounded for readability.

| First bounce | Required velocity after contact | Min initial velocity | Max initial velocity |
| --- | ---: | ---: | ---: |
| Update 1 | +2 | −0.000000238419 | +0.000000119209 |
| Update 2 | +4 | −0.000000715256 | +0.000000357628 |
| Update 3 | +6 | −0.000000715256 | +0.000000596046 |

Zero is the only integer in each interval. The larger inverse search over flight positions and deadlines is a separate numerical calculation. It assumes ordinary airborne butt slide, an unused bounce, normal gravity, static walls and floors, accepted quarters, no extra height correction and the indicated time of contact on 1541. The [case table](../instrumentation/fast-reset/lift41.csv) and [method](../instrumentation/fast-reset/lift41.md) give the precise scopes.

## Could an airborne action supply the missing velocity?

[LiftEntry.v](../proofs/LiftEntry.v) checks direct calls and assignments in the generated JP and US code and connects the earlier landing, timer and steering checks. These checks describe the local branches. They assume normal dispatch without an additional write through an alias or outside action.

* **Grounded butt slide** writes zero vertical velocity. Entering airborne butt slide has no special vertical kick in the airborne initializer. Holding A does not add one.
* **Slide kick** starts at +12. It can bounce and reset its own timer. That first bounce stays in slide kick. A subsequent landing can enter slide-kick slide. The kick uses the air routine that preserves facing even when the stick changes sideways travel.
* **Jump kick** starts at +20. An ordinary undamaged landing can lead to freefall landing. If that landing starts a fresh slide, the grounded update clears the old lift. A direct wall hit in jump kick zeros forward speed.
* **Airborne butt slide** provides the steering used by these plans. The normal action has no button transition into either kick while it is in progress. A first rebound spends the bounce and keeps its timer. An ordinary second landing can start a fresh slide.
* **Ceilings** cannot cancel the rise in the northeastern launch area by ordinary contact with a static ceiling. The proof excludes projected points on descending non-wall faces at X ≥ 0 and Z ≥ 1716 on both meshes. The statement is about exact static triangles.

Even allowing ±16 yaw around each of the 41 post-bounce facings, reaching −23216 requires at least 8,096 units of facing change modulo a full turn. At a budget of at most 513 units per steering update this takes at least **16 updates**. The proof uses the listed facings and that budget. A kick that preserves facing cannot replace the full steering sequence. A wall reflection or a different landing would need a fresh calculation.

## What if the game runs on Wii Virtual Console?

[Dolphin’s investigation](https://dolphin-emu.org/blog/2018/07/06/dolphin-progress-report-june-2018/) found a double-to-single conversion that can discard low bits. The early vertical sequence 0, −4, −8, −12 and the corresponding halves are exact. The more interesting conversion is the reciprocal used to build surface normals. The [alternate mesh experiment](../instrumentation/fast-reset/lift41cast.md) changed 580 normals, left every one of the 164 timing verdicts unchanged, and preserved both supplied remote launches. Synthetic quarter endpoints on 1541 flip the strict 100-unit test in both directions. No Wii VC replay has established which conversion is used at this site or that either endpoint is reachable.

## Next test and verification

A useful new search would work backward from **later** contact with 1541, allowing a stronger rebound and checking the 30-update air timer and 500-unit gap at each step. It would also need a way to start descending without a fresh ground slide erasing the descent. The quicker Wii-specific test is to compare a known slope height at the same integer cell on Wii VC before searching for threshold crossings.

The PSS audit passed with all 158 modules connected. The main boundary and `lift_entry_checked` use six allowed foundations, and `bounce_lift_checked` uses four. This is a local proof and calculator result. A controller-only box-star route and an unrestricted impossibility proof both remain open.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.LiftEntry lift_entry_checked \
  PSS.Proofs.BounceLift bounce_lift_checked
```
