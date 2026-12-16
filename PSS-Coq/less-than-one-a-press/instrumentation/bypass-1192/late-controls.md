# Can Mario steer after 1190 or 1191 with 306 speed left?

**The tested fast turns give two updates with at least 306 speed. Neither turn gets within 333 units of the T11 query in those two updates, even granting arbitrary steering at ordinary ground speed.** The JP replays keep Mario in first-person deceleration. Stick control returns on two slower approaches after freefall, with less than 277 speed left on the first controllable update.

nim identified T11. Kieran made the reference recordings. The tests here start from the prepared castle approach and normal slide entry. Mario uses only controller inputs in PSS. These are JP replay results, a static search and a conditional distance calculation outside Rocq.

## Two faster turns using the early release

The [selector](late-controls.cpp) follows the 44,269 distinct [early release starts](charge-downhill.md) in the static ground model through 3705 or the first unsupported step. It counts 5,315 westbound turns on 1190 and 7,183 on 1191. The [JP checks](late-controls.py) replay the fastest of each in that sample. Hold A across the warp or keep A up throughout. Neither history includes a new A press.

Release from 982 at 3582 using the same two earlier inputs as the early release route. Start the `via1136` template at 3583. Replace the indicated sticks, use C-up on 3610 and center after 3611.

| Target | 3583–3596 | 3601 | Walking change | 3610 |
| --- | --- | --- | --- | --- |
| 1190 | (−20, −120) | (−128, 83) | 3609 (85, 110) | (62, −78) |
| 1191 | (−25, −120) | (92, 42) | 3608 (99, −45) | (−97, 111) |

Both turn on 1192 at 3670 and 1038 at 3674. Both are on 1507 at 3677. The last contact of that update changes the outcome substantially.

| Pushes at 3677 | X, Z | Speed | Yaw | X, Z velocity |
| --- | --- | ---: | ---: | --- |
| 1190 twice | 1662.978, −6202.561 | −308.985321 | 20476 | −285.646, +117.806 |
| 1190 twice then 1191 | 1654.664, −6197.655 | −308.556366 | 29856 | −85.029, +296.609 |

The following three updates have no pushes on either line. On the 1191 line, by 3679 Mario is already at Z = −5613.990 with 306.556 speed but still at X = 1487.344. By 3680 the two speed magnitudes are 305.985321 and 305.556366.

## What the controller changed

On the fast turns **all 38,400 multi-poll trials preserved the neutral trajectory** on every checked movement update. This includes action, position, velocity, speed, facing, floor, ordered wall pushes, camera mode, the camera request and Mario’s sampled first-person bit. Both bits stayed set in slide camera mode 9. See the [local flag proofs and remaining obligations](../fast-reset/flags.md).

For each turn there are three histories. Hold inherited A, release inherited A on the first changed poll and leave it up, or keep A up from entry onward. Each history checks the following 6,400 sequences.

- Beginning at 3677, 3678 or 3679, take each of the 256 subsets of B, Z, L, R and the four C buttons. Hold the mask, alternate it with no buttons, or alternate it with its complement through 3681. Cycle through neutral, sticks (8, 0) and (7, 0), and opposite diagonals at different phases. This gives 2,304 sequences.
- On 3678 and 3679 independently choose every subset of B, Z, L, R, C-up and C-down. Use opposite full diagonals. This gives 4,096 sequences.

Twelve separate Start pauses, resuming with Start, also leave movement unchanged after accounting for the pause. These finite checks do not cover every possible sequence.

## How much motion is missing?

Use the necessary [direct query region](../../docs/t11-facing.md) X ≤ 919 and Z ≥ −5600.44. This gives Mario the entire quadrant and ignores other launch restrictions. For coordinates X and Z at the end of 3677, the shortest distance to this quadrant is the square root of `(X−919)² + (Z+5600.44)²`. Grant independent steering on every quarter. Bound each update’s horizontal path length by its speed magnitude plus 0.01. Any other displacement, including help from wall pushes, must supply at least the remaining gap. The Python check compares squared distances using exact rational arithmetic.

| Final turn | Distance | Extra needed after two ordinary updates | After three ordinary updates | After three with no speed loss |
| --- | ---: | ---: | ---: | ---: |
| 1190 | 957.106 | >342.115 | >36.120 | >30.120 |
| 1191 | 947.559 | >333.425 | >27.859 | >21.859 |

Ordinary updates lose one speed unit before moving. The third update is already below 306 on both lines. Keeping all the speed and steering would still require a fourth update or help from another source of displacement. The bound concerns these exits and these movement budgets. It permits neither an inference about all turns on these walls nor a global speed minimum.

### What Rocq checks

[SecondTurn.after_checked](../../proofs/SecondTurn.v) is included in the JP and US speed boundary. Start at X ≥ 1654 and Z ≤ −6197. Allow arbitrary intermediate headings. Count the launch update in the total n. Assume net horizontal displacement to the raw query is at most 310n + 16. The direct [903 → 1034 target](../../docs/t11-facing.md) with corrected X ≥ 919 requires **at least four updates**. Even three updates allow just 946 units, while the necessary displacement has components of at least 735 and 596.56. If the exit magnitude also covers the launch magnitude plus n, the exit must have **at least 310.045654296875** speed magnitude.

The target uses the modeled grade, table directions, finite coordinate and speed bounds, X ≥ 993 and Z ≤ −5614 at the start of the quarter. The travel and loss hypotheses are conditional. The proof does not characterize every wall push, an alternate grade or the newly observed 903 → 1038 contact.

## Where control actually returns

The [slower angled approaches](angled-downhill.md) do reach freefall near the corner. For each approach and both A histories, 256 alternating button sequences starting one update after the last westward turn give the same movement through the drop. The first subsequent air poll responds to the stick. Altering the stick changes the velocity without changing the facing. C-up with neutral stick restores the camera request on that poll while Mario’s sampled first-person bit stays clear.

| Approach | Last turn | Controllable poll | Largest speed magnitude sampled | B with neutral stick | Z with neutral stick |
| --- | --- | --- | ---: | --- | --- |
| `short` | 1190 at 3710 | 3715 | 272.818 | Dive at +46.650 | Ground pound at 0 |
| `east` | 1191 at 3705 | 3711 | 276.102 | Backward air knockback at +259.655 | Ground pound at 0 |

On `east` the B input actually reverses horizontal travel. With neutral input the velocity is (−149.776, +230.222). With B it is (+141.596, −217.649), away from the needed westward approach. Each air poll was tested with all 256 button masks and the nine stick pairs whose axes are −128, 0 or +127. No trial reaches the target pair on that poll.

## Reproduction

Use the [guide variables](../../docs/guide.md) and local JP Wafel Python.

```powershell
& $python -B "$pss/instrumentation/bypass-1192/late-controls.py" $movie
```

To repeat the optional selection in Ubuntu-24.04, first generate the [early release starts](charge-downhill.md#reproduce) and local surface dump. From the workspace root run

```bash
pss=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$pss/instrumentation/bypass-1192/late-controls.cpp" -o build/pss-tyler/charge-downhill/pick
cd build/pss-tyler/corner-study
../charge-downhill/pick < ../charge-downhill/combined
```
