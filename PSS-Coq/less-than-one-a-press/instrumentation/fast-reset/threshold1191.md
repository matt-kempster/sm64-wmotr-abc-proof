# How much speed gets Mario off the road beside 1191?

**The controller already clears the edge.** On [the +19536 approach](timing1015-search.md) Mario enters freefall at +288.17120361328125. Holding the rest of sample 3698 fixed, the [ground calculator](threshold1191.cpp) finds a minimum of **+276.985260009765625 on entry to freefall**. The controller has 11.185943603515625 to spare on this one movement. Changing earlier inputs can move Mario away from the starting position and change the threshold.

## Watch the second quarter of the movement

The [JP replay](threshold1191.py) uses Kieran’s opening and the ordinary window warp after the castle approach. On 3698 Mario is decelerating on 1502 at X 1575.1424560546875, Y −2287.62353515625, Z −6266.39892578125, facing +19402. Both camera bits are active. Keep the stick centered and advance once. The controller row keeps every field from that run. Each comparison changes only the signed forward speed immediately before the update.

| Run | Speed before 3699 | Intended X on quarter 2 | Result |
| --- | ---: | ---: | --- |
| Controller | +289.17120361328125 | 1687.125 | Freefall at +288.17120361328125 |
| Prepared minimum | +277.985260009765625 | 1683.00048828125 | Freefall at +276.985260009765625 |
| One float lower | +277.9852294921875 | 1683.0 | Grounded on 1507 at −276.9852294921875 |

X here is the intended coordinate before either wall check on quarter 2. The game subtracts one unit of speed before movement.

On quarter 1 the two pushes from 1191 leave Mario at X 1617.33935546875, Z −6250.681640625 in the prepared minimum. The next quarter takes him just past the wall’s endpoint, X 1683. There is no wall push on that quarter. The floor query returns 1653 at Y −8191 while Mario is still at Y −2282.16015625. The difference exceeds the 100-unit drop test. One float lower, the next quarter reaches exactly X 1683. Wall 1191 still pushes Mario, and he stays on the road.

The first-person flags clear on 3700 in the prepared minimum. With a centered stick, walls 974 and 975 push Mario out to X 2069.721 and Z −6468.737. He is moving east at +264.252 along X. On 3724 he enters backward air knockback, and on 3725 his speed reads −16. This continuation misses nim’s T11. The edge threshold says nothing about the least speed for a successful return to T11 or the box star.

## What Rocq establishes

[Drop1191.v](../../proofs/Drop1191.v) checks the JP and US triangle for 1191, its plane coefficients, the slope of 1502 and the sine and cosine for +19402. Use the fixed 3698 coordinates above. Keep both pushes on 1191 on quarter one, with radii 24 and 50 in that order. Use 1502 for both movement grades, use the resulting position without other pushes, and require the intended second quarter to pass X 1683 with Z below −6267. This is the local route around the endpoint.

The minimum for those tests is exactly 9,076,253 / 32,768 after the decrement and 9,109,021 / 32,768 beforehand. To bound all smaller nonnegative binary32 movement speeds, the proof propagates rounded intervals through the velocity, position and two sequential pushes. Fifteen intervals cover the smaller speeds without gaps. Each interval has intended X at most 1683 on the second quarter. The successful value passes the edge and radius checks and clears both coordinate limits. The interval proof does not assume increasing the speed always helps.

The minimum is conditional on the stated movement and collision sequence. The proof checks the height comparison on the recorded heights. It does not prove that the game always selects a particular floor, reaches the initial state at that speed or follows that sequence at every other speed. The controller example, prepared JP comparisons and wider scan below answer different questions.

## Can the extra speed buy a turn?

[Flight1191.v](../../proofs/Flight1191.v) and the last part of [Drop1191.v](../../proofs/Drop1191.v) give an exclusion for ordinary freefall after this crossing. Keep facing +19402. Let the normalized forward stick contribution range from −1 to 1 and sideways speed from −10 to 10. With initial and updated forward speed at most 512 on the checked high-speed branch, the first attempted airborne quarter goes past X 1747 and below Z −6283. For any chain of quarters with updated forward speed in [35, 512], every accepted movement goes east and toward decreasing Z. Stopped quarters may stay put. Extra pushes must go in those same directions. In that region the actual single-precision plane test for wall 903 fails on every finite query within the checked map bounds. The proof also gives a time limit. If all four quarters keep advancing with the checked air speed changes, 30 uninterrupted updates would require X above 8192.

[Void1191.v](../../proofs/Void1191.v) checks the surroundings. At floor query coordinates X ≥ 1684 and Z ≤ −6268, all upward static faces above the death floor have Y ≥ −2175. With query Y between −8192 and −2280 and up to one unit of downward height error, they fail the floor height check. Among the static walls with the checked vertical and projection ranges and up to 100 transverse padding, only 973–976 qualify. Their normals point east and toward decreasing Z. The wall result assumes the stated clipping conditions and pushes along the normals. It does not establish every float edge test or every possible action change.

**There is no speed in this ordinary flight family that gives direct T11 contact.** For the [actual controller continuation](after-drop1191.md), pressing Z immediately returns Mario to a rail at zero speed. A change of heading before the drop, a different landing or a new charge would require another argument. The 306.046 comparison on the [timing page](timing1015-search.md) was a speed budget, not a requirement for leaving the road here.

## Extent of the check

The ground calculator enumerated every positive binary32 **pre-update** speed greater than 1 and at most 520, covering 75,628,544 values. It assumes the same grounded deceleration action and applies the static collision model for up to four quarter steps. None of the 67,829,276 tested values below the minimum dropped on any quarter. The model returned no unsupported steps. The first successful band contains 1,984,086 values. At or below 1 the action can change, so the enumeration excludes those speeds. JP comparisons at 0 and 1 both went into stomach slide.

| First pre-update speed word (decimal) | First value, rounded | Until next row |
| ---: | ---: | --- |
| 1065353217 | 1.000000119 | Grounded |
| 1133182493 | 277.985260010 | Quarter 2 drop |
| 1135166579 | 338.534759521 | Grounded |
| 1137768105 | 417.927032471 | Quarter 3 drop, just this one value |
| 1137768106 | 417.927062988 | Grounded |
| 1137768133 | 417.927886963 | Quarter 3 drop |
| 1138649213 | 444.816314697 | Quarter 2 drop |
| 1139015269 | 455.987457275 | Quarter 1 drop through 520 |

The JP checks agree on 526 sampled words for each A history, including both sides of every transition and the 513 consecutive words centered on the minimum. The one-word island shows why binary search alone is unreliable here. The exhaustive result is for the calculator, and the JP checks cover selected values. The prepared comparisons are separate from the controller witness.

## Reproduction

Use the existing JP surface dump in `build/pss-tyler/corner-study`. From the workspace root in Ubuntu-24.04 run

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/when1015
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/threshold1191.cpp" -o build/pss-tyler/when1015/threshold1191
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=3 ../when1015/threshold1191
```

In PowerShell, use the replay variables in [west1509](west1509.md#reproduction).

```powershell
& $py -B "$f/threshold1191.py" $movie
```
