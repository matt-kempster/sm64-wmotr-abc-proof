# Prepared pickup from the 1191 controller position

**The 1191 position supports a full box-star finish with inherited A after two motion changes.** The [JP replay](late-finish91.py) follows the [early 1191 return](late-branches.md) from normal PSS entry after the prepared castle approach. nim identified T11 and Kieran made the reference recordings.

At sample 3677 Mario leaves 1191 at (1654.664307, −2278.462646, −6197.654785) with **−308.556366 and yaw +29856**. Keep the controller position, camera and action. Supply **+318.091552734375 and yaw −6416**, center for two updates, then supply only **yaw −13936** after 3679. Center for two more updates. There are no further changes to game state. The first change requires 9.535187 more speed magnitude as well as a sign change and a different facing. A controller method for producing these two changes is still missing.

| Sample | Result at the low endpoint |
| ---: | --- |
| 3681 | 903 → 1034 at nim’s T11, freefall at +314.091553 |
| 3683 | Land on 1033 at +312.998688 |
| 3684 | Butt-slide air |
| 3740 | Z after 58 steering inputs |
| 3742 | Target box breaks |
| 3751 | Star identified by its parent box |
| 3854 | Mario uses that child in pickup action 0x1904 |

All **73 consecutive binary32 speeds** from +318.091552734375 through +318.09375 collect via 903 → 1034 with identical steering and inherited A. The next lower value +318.091522216796875 changes the second contact to **1038**. [It still collects](late-aim.md). This is a local change of triangle at the fixed position, timing and headings. With A up throughout, both endpoints land on 1033 but the box stays intact through 3854. At the upper endpoint, each of the seven comparisons omitting one or more of the three field changes misses the 903 → 1034 pair during the four scheduled updates for both histories.

The original negative preparation at −318.09375 with yaws +26352 and +18832 reaches exactly the same launch position as the upper positive endpoint. It lands on 1033 at −311.000885 and falls below Y = −5500 by 3736 with the same steering under either A history. Keeping the physical launch direction while reversing the sign and facing changes later play.

Use the [guide variables](../../docs/guide.md) in PowerShell at the workspace root.

```powershell
& $python -B "$pss/instrumentation/bypass-1192/late-finish91.py" $movie
```
