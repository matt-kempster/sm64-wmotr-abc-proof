# Carrying a heading through the chute with B

**A jump kick carries a chosen walking angle across the mouth in midair. Landing still starts a butt slide.** In 291 such JP controller trials a fresh C-up tap on landing left the recorded movement unchanged through the next two updates, when every speed magnitude was below 310. A was already held before entering PSS.

## A matched example

From the usual prepared castle approach, window warp and floor 982 charge, use [fast44](../air-1044/starts.py) to 3606. The [replay](aim-kick.py) prints the next 19 walking sticks, ending at X −7122.631, Z 4168, speed −363.984 and facing −6144. On 3626 use (55, 97) with C-up, with or without B. Follow with (−2, 112), (−3, 112) twice, (−4, 112) and (−5, 112). Samples mark completed updates.

| Sample | B and C-up with inherited A | C-up with inherited A | B and C-up with A up |
| --- | --- | --- | --- |
| 3626 | Jump kick −363.134 | Walk −362.884 | Moving punch −355.984 |
| 3627 | Air over 778, −362.283 | Decelerate −361.884 | Moving punch −347.984 |
| 3629 | Land on 782, −360.582 | Decelerate −359.884 | Butt slide −99.210 |
| 3631 | Butt slide −99.210 | Decelerate +357.884 | Butt slide −97.633 |

The kick keeps −6144 facing through landing. At 3627 Mario is at X −6671.017, Z 3915.501, with nominal travel yaw +26624 because speed is negative. C-up alone changes the facing to −8192 before crossing. It retains high speed longer, reflecting on 3630. B alone with A held reproduces the kick movement through 3631. Adding a second C-up tap to the B+C-up version on 3629 sets the first-person input bit on 3630. Mario still butt slides and the request clears on 3631.

## Testing three westward travel directions

The [walking lookup](../../docs/heading-control.md) distinguishes facing and signed travel. We tested distinct pad prefixes for each of the following nominal directions, retaining the integer angle before the trigonometry table drops the low four bits.

| Travel | Facing with negative speed | Walk prefixes | Greatest net westward displacement through landing |
| ---: | ---: | ---: | ---: |
| −19890 | +12878 | 36 | 0 |
| −14033 | +18735 | 33 | 82.374 |
| −14352 | +18416 | 40 | 544.382 |

All 109 kicks kept the chosen angle and speed below −310 through landing on the eleventh update. None entered the mouth in that interval. The west wall limits displacement. Removing B with all sticks fixed gave no update in those eleven with both the requested facing and speed below −310.

## Scope and reproduction

The script varies the first walk stick, turns one way then reverses once, and tries a final stick for each exact target. It also tests walking facings within ±8192 while Z > 4067. It aims the kick sticks opposite facing relative to camera yaw for eleven updates, then centers for eight. It deduplicates identical walk inputs. The mouth test uses −6869 ≤ X ≤ −5845, Z ≤ 4067 and Y > −4600.

Of 841 additional walks, 291 crossed that region in a jump kick at speed below −310 with their original facing. On those same 291 inputs removing B never produced that fast facing in the region over 19 updates. A second C-up tap on each kick landing preserved the observed action, floor, facing, position and signed speed through two more updates, comparing position and speed to three decimals. Every case butt slid on both updates. The A-up column is a separate control for the example only.

Run from the workspace with the [guide variables](../../docs/guide.md).

```powershell
& $python -B "$pss/instrumentation/fast-reset/aim-kick.py" $movie
```

These are finite tests outside Rocq. They leave other kick locations, landing surfaces and the complete route to nim’s T11 and Kieran’s finish open.
