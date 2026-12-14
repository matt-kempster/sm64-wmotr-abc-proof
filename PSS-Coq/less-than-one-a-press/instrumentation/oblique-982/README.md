# A sideways return to floor 982

**Controller input can produce more than 8.45 sideways speed on the return to 982.** Mario lands with X velocity +8.454833 at sample 3586. An extra air update lowers his Z velocity to +398.606781. The fastest freefall departure one update later has signed speed −399.817322, short of the 401.214 magnitude required by the [conditional 1042 exit calculation](../../docs/transport-1042.md#how-different-would-the-last-return-on-982-have-to-be).

The [JP replay](verify.py) uses the ordinary PSS spawn via the prepared castle window approach. It changes only the controller in PSS. All [recorded rows](observations.csv) agree with A released and with A held from before the warp. nim identified T11. Kieran developed the reference recordings, including the opening used here.

## Getting the extra sideways speed

Play the [east charge](../east-charge/README.md) through sample 3580. Follow these [raw stick inputs](inputs.csv), maintaining the A history without pressing other buttons. Each row describes the state after the input.

| Sample | Stick | X velocity | Z velocity | Signed speed | Result |
| ---: | --- | ---: | ---: | ---: | --- |
| 3581 | (−18, −69) | −1.876 | 399.846 | −399.846 | Land on 982 |
| 3582 | (24, −124) | +1.106 | 400.880 | −400.881 | Leave the edge |
| 3583 | (−22, −74) | −1.697 | 399.994 | −399.991 | Land on 982 |
| 3584 | (25, −127) | +1.377 | 401.020 | −401.023 | Leave the edge |
| 3585 | (−42, −64) | −4.071 | 399.959 | −399.945 | Still airborne above 982 |
| 3586 | (109, −104) | **+8.455** | 398.607 | −398.631 | Land on 982 |
| 3587 | (0, −128) | +8.412 | 399.729 | **−399.817** | Leave the edge |

The earlier [one-stick test](../charge-conditions/README.md#varying-the-last-air-stick) fixed the preceding flight. Here two previous cycles change the facing and the departure point. At 3585 Mario moves toward negative X. Eight pushes from 768 keep his Z at −1828. He finishes at X = −5746.054199, just **0.004395 units above** the sloping floor. Remaining airborne lets him steer back toward positive X on 3586 and land on the same rail.

The extra lateral movement cannot recover the lost Z speed in this example. The horizontal length on landing is about 398.6964. Even combining the same X with a hypothetical Z of 400.000244 would give about 400.0896 before the ground update. The observed return falls well below that combination.

## Does the charging cycle survive?

Yes. After the 3587 release, (−65, −40) lands on 982 at X = −5742.006836. Another six returns follow. At sample 3601 Mario leaves at −401.041870, with only +0.156621 X velocity. He regains speed while giving up the large sideways component.

An exhaustive released-A check at the **single landing on 3586** gives 42,087 freefall departures and 23,449 stomach slides over all 65,536 stick pairs without buttons. The best freefall speed is −399.817322. Replacing the 3587 input with (8, −117) retains +8.748489 X velocity on departure and gives −399.816376, the fastest such departure with absolute X above 8.45. The verifier checks this alternate input under both A histories.

These are finite replay results. The 8.45 condition is necessary under the specified flight and transport assumptions. Meeting it alone does not meet the release-speed condition. Other charge histories and other ways to bring speed uphill remain open.

## Reproduce

From the workspace root, use the [guide's PowerShell variables](../../docs/guide.md).

```powershell
& $python -B "$pss/instrumentation/oblique-982/verify.py" $movie --all-sticks
```

Omit `--all-sticks` to replay the two A histories and alternate departure without repeating the 65,536-stick check.

For the released-A controller route, the stock US movie agreed with JP on position, velocity, action, signed speed and facing at all 3,567 samples from 35 through 3601. To check the local observer trace, append `--stock build/pss-tyler/side982/oblique982-us.csv`. The [delayed return proof](../delayed-limit/README.md) now bounds this branch below 400.678 in magnitude under its stated conditions.
