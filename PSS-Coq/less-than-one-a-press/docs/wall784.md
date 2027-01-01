# Slowing down along wall 784

**Mario can build more sideways speed while travelling less than half as far downhill per update.** With the box already broken, the best measured run for low speed along the rail keeps pressure on 784 for 21 consecutive updates. He bounces with about 73 units of Z still to go before the end of the wall. The immediate obstacle is his facing.

All new runs use the JP game calculator, starting at the PSS window with inherited A. They follow Kieran’s opening and break the box on sample 4245. The replay checks the child star on 4254, at the branch points and through the selected continuations. Each branch point comes from controller inputs. No position, velocity, action, facing or camera state is supplied.

## What changed

On the [new stomach slide](../instrumentation/fast-reset/brush784_trim.csv), start the turn after sample 6636. Leave the wall briefly and move west, as far as X −5918.164 on 6655. Steer back east across floor 1404, contacting 784 on 6664. Keep steering into the wall. The game pushes Mario back four times per update while his stored sideways velocity keeps increasing. During the final part of the charge his downhill velocity starts to fall.

| Measurement | [Earlier east descent](climb-barrier.md#can-a-downhill-retreat-build-sideways-speed-against-a-wall) | New stomach slide |
|---|---:|---:|
| Consecutive contacts measured in whole updates | 13 | 21 |
| Samples | 6732–6744 | 6664–6684 |
| Mean Z advance over the last 13 contacts, 12 intervals | 33.272 | 14.865 |
| Height lost from first to last contact | 43.694 | 33.387 |
| Final stored X, Z | +20.201, +37.354 | +24.180, +13.240 |
| Final speed directed into 784 | 21.226 | 24.536 |
| Final speed along 784, downhill | 36.782 | 12.567 |

The wall is tilted slightly in plan view. For the horizontal wall normal (nx, nz) and stored slide velocity (u, v), use −nx u − nz v into the wall and nz u − nx v along it. The velocity directed into the wall is speed the slide calculation keeps even though the collision stops actual travel in that direction. On the new run, the last movement advances 12.489 units along the wall. Mean Z advance over the comparison interval fell **55.3%**. The final stored downhill component along the wall fell **65.8%**, and the component into it grew **15.6%**.

These objectives differ. The [24-contact run](../instrumentation/fast-reset/steer784_streak.csv) ends with only 12.272 inward speed. The [strongest inward charge](../instrumentation/fast-reset/steer784_highX.csv) reaches 30.610 inward and 19.906 downhill along the wall at Z −1778.216. The wall ends at −1778.

## Why the slow charge ends

At sample 6684 the slide points at +11156 while Mario faces −27933. Wall 784 has normal yaw −16669. That puts his facing 11264 units from the wall normal, within the glancing range 10922–21845. On the next update, his facing advances by 512 to −27421, leaving only **10752**. He misses the cutoff by **170 yaw units**, about 0.93 degrees. The collision reflects his velocity back across the road.

The JP calculator tried all 65,536 raw signed-byte stick pairs with A held on the next input, separately for the final stomach slide, the [earlier stomach slide](../instrumentation/fast-reset/brush_alt784_least.csv), its [first version](../instrumentation/fast-reset/brush_alt784_best.csv) and [the butt slide](../instrumentation/fast-reset/steer784_charged.csv). Each set gave the same next facing and lost the inward velocity. On the butt slide it also tested 375 other combinations of A, B, Z and C-up with 25 sticks. Those are finite one-update results. They leave earlier changes and other action histories open.

## What the proofs rule out

The three results below are conditional on the indicated ground motion. They check different parts of the same route. None bounds the height of every climb.

* **Arriving at the wall.** [BrushEntry](../proofs/BrushEntry.v) takes a point where stored Z speed is nonnegative and at least X speed. Until first contact, require positive X speed, nondecreasing X, X at most −5870 and X progress of at least 0.99 times the new X speed minus 0.01 per step. The contact itself may stop that progress. If starting at X ≥ −6461, the attempted contact velocity (p, q), p > 0, satisfies q ≥ 0.036p + 0.66. From X ≥ −5950 it satisfies **q ≥ 0.59p + 0.66**. At p = 24.180 the latter requires q ≥ 14.926, so Mario cannot arrive directly with the final low downhill speed from this nearby turn. Spending time on the wall genuinely helps. In the induction, lowering the guaranteed slope of the velocity vector from 1 to m costs at least 710(1−m)² units of eastward travel.
* **Keeping pressure.** [Brush784](../proofs/Brush784.v) checks JP and US wall yaws, the arctangent lookup and the slope accelerations of 1389, 1404 and 1409. For consecutive ordinary glances from a facing of −5500 to +5177 modulo 32768, v ≥ 1.8 and −0.03v ≤ u ≤ 0.56v, it proves **v ≥ 1.8 and u ≤ 10v** throughout. Each incoming v must be at most 101. Each new u must be at least −0.03v. A separate terminal result covers incoming facing 4666–5177 modulo 32768, v ≥ 6 and v ≤ u ≤ 10v. Under the stated stick and angle conditions the next facing cannot glance on 783 or 784. This predicts a reflection when the collision takes place on ordinary slippery ground. It does not force a collision.
* **Keeping downhill speed low.** [BrushSlow](../proofs/BrushSlow.v) narrows the initial ratio to u ≤ 0.52v and caps each incoming v at 18.4. At any length of uninterrupted pressure, **u ≤ 2.13419v**. At u ≥ 24, v must exceed **11.245**. The final stomach slide begins at u/v ≈ 0.511 and never reaches 18.4 downhill. This excludes slowing to a crawl while keeping this much stored sideways speed in that family.

The sliding model uses [HillFuel.turn](../proofs/HillFuel.v) with its steering, normalization, rounding and friction allowances, plus the checked gravity range. The wall proofs use the signed facing update, a lookup tolerance of one arctangent index and a glancing response at each step. A speed cap, an intervening reflection, a missed contact, another floor outside the gravity range or a different action requires a separate argument.

### How close are we to the bound?

The [calculator](../instrumentation/fast-reset/steer784_bounds.py) replays five histories. It checks the wall IDs of all four pushes per contact, floor transitions, yaw, displacement and the turn inequalities using exact rationals for the recorded binary values. The fitted numbers witness the mathematical inequalities. Only the recorded controller bytes drive the game. This is a separate check of the model against the traces.

There is a tighter **calculator bound** for the last six updates. On 6678 the facing modulo a half turn is 1763. The index in the BrushSlow invariant is at most 14 since −5500 + 512 × 15 = 2180, giving u ≤ 1.39790v. Both stomach-slide runs considered below have the stronger starting condition **u ≤ 1.33v**. The recorded velocities are (+21.09637, +15.88907) and (+21.03567, +15.87168). Write the bound as u ≤ mv − b, starting with m = 1.33 and b = 0. For each of the next six turns take K = 0.05001. With positive pre-normalization X, the steering term A = u + kv is at most (m + K)v − b and kA ≤ KA. Substituting into the two slide equations gives

```
m' = (m + K) / (1 − K(m + K))
b' = 0.95 × (1.049m' − 0.351 + 0.998(1 + Km')b)
p ≤ m'q − b'
```

Here p and q are the next stored X and Z velocities. For p > 0.56q and q ≥ 1.8, X speed exceeds 1.008. Slope and rounding alone cannot supply that, so A > 0. If p ≤ 0.56q, restart at m = 1.33 and b = 0. That leaves fewer high-ratio steps to reach the target.

At X speed 24.179785 on sample 6684, the calculation gives **Z speed at least 12.65896**. The measured value is 13.24022, leaving at most **0.582** more units of Z reduction at the same X speed with these conditions. If displacement along the wall is at least 99% of projected velocity minus 0.01, as checked here, the final step at X speed ≥ 24 also advances more than 11.78 units along the wall.

### How long can the strongest part last?

I used X speed ≥ 24 and Z speed ≤ 14 as a benchmark for simultaneous sideways speed and slow descent. The game itself has no such test. The table gives the calculator's lower bound on Z speed at X speed 24, rounded to three decimals.

| Consecutive high-ratio steps | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum allowed by the inequality | 16.963 | 15.966 | 15.041 | 14.177 | 13.364 | 12.596 |

This rules out the first four updates of the six. A [second controller run](../instrumentation/fast-reset/brush784_pair.csv) achieves **both remaining updates**. On 6683 the stored vector is (+24.000023, +13.941914). On 6684 it is (+24.434177, +13.449653). The last two raw sticks are (−125, 78) and (−78, −8), with inherited A. This run and the slowest single update use different inputs.

Two is therefore the maximum for this six-update comparison starting from the stated range under the ordinary-motion assumptions. The affine calculation and its application to the controller histories are separate from the Rocq theorem. A larger initial X/Z ratio, an earlier intervention or a different collision can change the result.

### What would it take to get three?

Changing the starting ratio in the same calculation to **1.348** still gives a fourth-step Z floor of 14.000890 at X speed 24. To qualify three times in this stretch, Mario needs an X/Z ratio **above 1.348 on 6678**, or a departure from these motion conditions. This is necessary and may still be insufficient.

I tried varying the first 14 sticks after contact on 6664. The [best earlier turn](../instrumentation/fast-reset/brush784_early.csv) among 16,427 trials reached a ratio of **1.340684**. It is another useful tradeoff. On 6682 it reached (+24.0711, +14.3931), followed by two qualifying updates. On 6684 it reached **25.304 into the wall and 12.676 along it**. That is more sideways pressure than the slowest line at a cost of 0.109 in speed along the wall. This history ends at 6684. The recovery figures below belong to separate inputs.

## Can he climb back after the charge?

**He can reverse direction. He still loses height overall.** The first [release comparison](../instrumentation/fast-reset/steer784_release.py) tries two to four steering phases from the last eight pressure updates of three lines. In 9,216 trials of 64 updates each, Mario stayed sliding. One faster approach already reversed Z velocity within that time. The two slower approaches came close.

The [longer search](../instrumentation/fast-reset/turn784.py) varies the switching times and angles for up to 115 updates. A local gain measures height recovered from the lowest point since the branch. The last column instead compares height on a negative-Z update to the height where the inputs branched. The two best values can come from different runs.

| Controller branch | Schedules | Reversed Z | Largest local gain | Best height relative to branch while Z speed was negative |
|---|---:|---:|---:|---:|
| [Exact final stomach slide, after 6684](../instrumentation/fast-reset/turn784_trim_gain.csv) | 6,850 | 4,727 | 3.308 | −43.654 |
| [Earlier stomach slide, after 6684](../instrumentation/fast-reset/turn784_least_gain.csv) | 6,632 | 4,224 | 3.213 | −41.669 |
| [Butt slide, 6677–6688](../instrumentation/fast-reset/turn784_charged_gain.csv) | 7,929 | 3,906 | 8.222 | −40.793 |
| [Faster butt slide, 6707–6718](../instrumentation/fast-reset/turn784_highX_gain.csv) | 7,961 | 4,990 | 8.600 | −23.060 |

The first row really does keep the full slow charge. The archived run reflects on 784 on sample 6685, crosses the road and hits wall 779 above floor 1585 on 6720. On 6739 its stored Z velocity becomes negative on 1410. It reaches wall 770 moving uphill on 6756. Y rises from −4100.534 to −4097.226, **72.573 below** the −4024.653 release. This is a grounded reversal. Contact with 1585 here is a floor observation during a slide, with no airborne rebound.

The largest recovery in the table starts changing the faster route on 6711. It passes from 784 to 770 before the reflection, hits 779 and returns to 770. It drops 87.015 from the branch on 6710 before regaining 8.600. These finite trials leave longer returns, approaches with a different first contact and action changes open.

**Next priority.** Test a higher crossing to 779, measuring the height at which Mario can already turn uphill. In particular, start with the faster line that reverses near Y −4057.060. Optimizing only the drop after the turning point favors trajectories that lost much more height earlier. The [climbing record and conditional ceiling](climb-barrier.md) are unchanged.

## Reproduction

Use the PSS project directory and the [existing controller export and surface table](climb-barrier.md). The [stomach-slide instructions](../instrumentation/fast-reset/brush_alt784.txt) give the earlier searches. The first command group below reads the archived inputs. The others regenerate the searches. The CSV suffixes are joined to the verified window prefix in code. On the return CSVs, inward and tangent always use the wall-784 axes, even while crossing the road.

```powershell
$jp = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$f = 'instrumentation/fast-reset'
& $jp -B "$f/verify784.py"
& $jp -B "$f/steer784_bounds.py"

& $jp -B "$f/steer784.py" 12000 784
& $jp -B "$f/steer784_end.py"
& $jp -B "$f/brush_alt784_face.py" 17000
& $jp -B "$f/brush_alt784_sticks.py" face-least
& $jp -B "$f/trim784.py"
& $jp -B "$f/trim784.py" pair
& $jp -B "$f/trim784.py" early
& $jp -B "$f/brush_alt784_sticks.py" trim
& $jp -B "$f/steer784_release.py"
foreach ($case in 'trim','least','charged','highX') {
    & $jp -B "$f/turn784.py" 7200 $case
}
```

The [butt-slide search](../instrumentation/fast-reset/steer784.txt) tried 13,227 schedules. The [facing and stick-strength search](../instrumentation/fast-reset/turn784.txt) tried 19,764, including different releases near the floor seam. The [final refinement](../instrumentation/fast-reset/trim784.txt) kept the first pressure contact and tried 23,889 suffixes by varying one of the remaining 20 sticks at a time. Counts describe search work. Some schedules can give the same controller inputs.

The JP calculator reproduced all 11 archived suffixes checked by `verify784.py`. The [final search log](../instrumentation/fast-reset/trim784.txt) also records the 22,375 pair trials and 16,427 earlier-turn trials. These counts are separate from the 23,889 single-update refinements.

The selected PSS audit passed with Coq 8.16.1 and CompCert 3.15. All 230 proof modules reach MainTheorem. The source inventory, proof-hole and link checks passed. BrushEntry and Brush784 each used six allowed foundations, and BrushSlow used four. The audit checks the proof statements under their hypotheses. It does not certify the calculator or the full game.

Run the selected audit in Ubuntu WSL.

```bash
OCAMLRUNPARAM=o=9,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1200 --assumption-timeout 1200 \
  PSS.Proofs.BrushEntry brush_entry_checked \
  PSS.Proofs.BrushSlow brush_slow_checked \
  PSS.Proofs.Brush784 brush784_checked
```
