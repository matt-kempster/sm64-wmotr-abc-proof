# Getting through the west bend

**Skipping every other wall contact works.** After breaking the box, Mario can climb the straight, follow walls 785 and 1130 around the bend and peak on floor 1406. Two different controller histories get him to exactly **Y −3906.93408203125**. His box star is still active. Neither run collects it.

| Question | Current answer |
| --- | --- |
| How much did Mario climb from the room floor at −4587? | **680.06591796875** |
| How much higher is that than the [old east record](climb-height.md)? | **34.061767578125** |
| Is there a matching upper bound? | Yes for four ordinary updates from the final contact region below |
| Is that the maximum for all legal controller histories? | **Unknown** |

## What changed on the controller?

Start at the normal window warp with A held. Kieran supplied the original opening. Both [JP calculator runs](../instrumentation/fast-reset/west_rhythm.py) use the existing inherited-A opening. The rollout breaks the box at sample 4245, at Y −4368. The checker follows the child of that box from 4254 to the peak. At 4458 Mario has stopped against wall 773 on the room floor.

Walk slowly to turn, then press B for a jump kick. The earlier [slow turn](climb-barrier.md#a-slower-turn-near-the-west-wall) landed 17.639 units short of the wall. Delaying the kick and changing the stick gets Mario all the way to X −6819. On the first line he lands at Y −4582.890137. The gain from that landing is 675.956055. The room floor is the fixed reference for comparing different routes.

| Event | First line | Second line |
| --- | ---: | ---: |
| Jump kick | 4478 | 4485 |
| Land on 778 | 4488 | 4495 |
| Alternating hits and misses on 779 and 772 | 4489–6759 | 4496–6748 |
| Contact every update on 785 | 6760–6925 | 6749–6913 |
| Contact every update on 1130 | 6926–7109 | 6914–7097 |
| First contact with floor 1406 | 7109 | 7097 |
| Highest completed update | **7111** | **7099** |
| X and Z at the peak | −6793.059082, −2678.662354 | −6793.407715, −2678.610596 |
| Raw controller polls from sample 34 | 7,078 | 7,066 |

On the straight, deliberately drift a little away from the wall on one movement, then steer back into it on the next. On the first line Mario alternates between facing +16201 on contact and +16713 on the miss. Across 2,271 updates he hits on 1,136 and has no wall push on the other 1,135. A missed contact gives him a turn of +512 that the next contact cancels. This keeps his facing useful for the bend.

At 785, change the pattern. Hold the earlier facing of +16201 by bringing the slide direction to +32585 before each reflection. The difference is exactly a quarter turn. The game leaves his facing alone and reflects the stored slide heading to +32381. That gives about (+0.153360, −3.997059) in X and Z. Mario keeps touching the wall for **350 consecutive updates** across 785 and 1130. The first line also changes the forward component of the stick on 7060–7081 to time the last contact.

Both runs finish in the same integer floor cell (−6793, −2678). The game truncates Mario's X and Z toward zero before looking up the floor. This is why the different coordinates in the table give the same height.

## What Rocq establishes

[WestRhythm](../proofs/WestRhythm.v) checks the JP and US wall angles, direction tables, generated slide reflection syntax and the earlier facing correction result. Write the desired bend facing as 16384 − a, with a between 1 and 285. With headings 32768 − b on a miss and 32768 + c on the return, a < b ≤ 1024 and 512 − a < c ≤ 1024 suffice to restore that facing after each pair. Any finite list of such pairs works for the angle calculation. On the bend the heading 32768 − a retains the facing and reflects to 32198 + a. The two runs use a = 183 and 204. The proof concerns the heading tests. The controller replays show where the contacts actually happen.

[WestCrest](../proofs/WestCrest.v) checks floor 1406 and its slope on both maps, then covers the following release region just after the final reflection.

| Coordinate or stored slide component | Inclusive range |
| --- | ---: |
| X | −6794.420 to −6794.340 |
| Z | −2674.536 to −2672 |
| X velocity | +0.141 to +0.153361 |
| Z velocity | −3.9976 to −3.997 |

For each of the next four updates the theorem uses the [ordinary slide equation](../proofs/ClimbLimit.v). Steering can vary within ±0.05001, normalization within 0.998–1.002 and friction within 0.95–1.001. It allows ±0.001 error in each slope term. On each axis travel is 0.991–0.992 times the new component, with another ±0.001 allowance. The proof divides the first two steering choices into ranges so that it keeps track of the tradeoff between moving sideways and moving uphill.

The positions miss the one higher corner cell in the checked rectangle. For all four completed movements the floor 1406 height is **at most −3906.93408203125**. By the fourth, Z velocity is at least +0.885, back downhill. This assumes the same support and the stated movement bounds. It does not cover another collision changing that movement, a different action, an earlier release outside the region or a later return. The replay checks that both releases lie in the region and both peaks attain the bound. Rocq does not execute the complete controller history.

## Can a different input or a second climb improve it?

The [follow-up calculator](../instrumentation/fast-reset/west_followup.py) branches exclusively from the continuous window histories. On each line it tries all 65,536 raw stick pairs with A held on the update that moves from 1408 to 1406. It also tries 32 combinations of inherited A held or released, B, Z, R and C-up with ten stick choices on each of seven updates around the crest. Released A stays released. Across 135,552 trials including repeated choices, the changed update always ended in stomach slide. Keeping the subsequent recorded sticks, then going neutral, never beat the record through two updates after the peak.

A second turn does bring Mario back to the wall. Starting at 7111, hold one of 32 directions relative to slide yaw for 4, 8, 16, 24 or 32 updates, then change to one of the same 32 directions. The calculator checks up to 96 further movements, stopping past Z −1600 or below Y −4100. In **1,669 of 5,120** trials the game reports 785 or 1130 again after the switch. None of the checked updates after the switch reaches a rail floor or improves the record. The highest wall return is on 1130 at Y −3942.710449, 35.776 below the peak.

The problem at recontact is direction. The smallest stored Z velocity at those first returns was **+19.409420 downhill**. The successful climb uses about **−4 uphill**. At each first return we tested 32 stick directions relative to slide yaw for 12 more movements. In all **53,408** continuations every one of the 12 endpoints was below its own contact height, by at least 2.684814. This leaves open varying the stick more often, changing actions or returning much later.

## How much does this help with the rails?

The charging position on **982** is at (−5741.994629, −3925.243164, −1828). The new peak is **18.309082 higher**, on the other side of the road. In 1,008 descents from 7111, none ended an update on 981 or 982. The highest return to wall 783 or 784 was Y −4005.269775, still 80.027 below the charge. The closest horizontal pass to the rounded charging point missed by 151.591. These trials use 14 initial delays, then 72 stick directions relative to the slide, with up to 105 updates after the delay.

Even the nearer **west rail** is awkward. At the first peak's height, the closest cell on 1131 or 1133 passing the horizontal triangle and floor height tests is on 1133 at (−6850, −2512). Its horizontal distance has infimum 175.175. A single ground quarter moving at most speed/4 + 0.001 without wall pushes would require at least 700.696 speed to cover that distance. This is a one-quarter restriction from this particular point. A route involving multiple movements, a higher query or a ledge grab has different conditions.

**nim's T11 is a separate overlap.** In [Kieran's original US recording](../rail-entry/README.md) Mario starts at +342.845001. The [sample 8 reading](../rail-entry/start-speed-cutoff.csv) is +334.845001. After deceleration the fourth ground quarter contacts 903 and 1034 at **+333.845001**. The [next sample](../rail-entry/upstream-approach.md) shows yaw −13916 and (X, Z) = (919.297, −5598.276). Use the contact speed and yaw as the benchmark for this entry. The [earlier controlled comparisons](../rail-entry/speed-cutoff.csv) distinguish merely touching both rails from getting the immediate landing that leads to the star. Neither measurement sets a universal minimum. Connecting the new western climb to [982 and the T11 flight](t11-return.md) with controller inputs remains open.

## Reproduce

From the PSS project directory with the existing local JP calculator and opening movie, create the opening export if absent. Both climbs then replay a second time from the window with the raw pads alone. The script checks the pad digests, box, child, actions, wall schedule and peaks. Use a new export directory if retaining the raw inputs locally.

```powershell
$jp = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$f = 'instrumentation/fast-reset'
if (!(Test-Path build/climb-continuous.csv)) {
    & $jp -B "$f/climb_continuous.py" --movie ../../../build/pss-tyler/into1044/fast44.m64 --export build/climb-continuous.csv
}
& $jp -B "$f/west_rhythm.py" --export build/west-verified
& $jp -B "$f/west_followup.py"
& $jp -B "$f/west_followup.py" --sticks
& $jp -B "$f/west_followup.py" --turns
```

Use Ubuntu from the same project directory for the selected audit. All 221 modules passed integration. The assumptions checks reported six allowed foundations for the main theorem and WestRhythm, and four for WestCrest.

```bash
OCAMLRUNPARAM=o=12,i=1048576 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 540 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.WestRhythm west_rhythm_checked \
  PSS.Proofs.WestCrest west_crest_checked
```
