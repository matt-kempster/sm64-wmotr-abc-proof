# Checking the two lower-rail record releases

The [replay check](verify.py) reproduced the signed speed and both horizontal velocity components **bit for bit** at both the air landing and the following ground release. These are the two released-A JP controller lines in the [speed report](../../docs/speed.md). Both examples meet the numeric conditions of the tighter column of [the Rocq result](../../docs/charging-limit.md).

| Measurement | Floor 982 at wall 768 | Floor 1131 at wall 767 |
| --- | ---: | ---: |
| Air and ground samples | 3583, 3584 | 1986, 1987 |
| Raw air stick | (−8, −128) | (15, −64) |
| Raw ground stick | (8, −128) | (−9, −121) |
| Air X velocity | −0.18406731 | +0.65878254 |
| Air Z velocity | +400.00021362 | +399.99813843 |
| First air query Z | −1728.0 | −1728.00048828 |
| Length before steering | 400.00024414 | 399.99868774 |
| Length after rotation, before renormalization | 400.00012207 | 399.99832153 |
| Slope yaw | −102 | −1835 |
| Loss factor | 0.9999976754 | 0.9999923706 |
| Signed release speed | **−401.12072754** | **−401.37518311** |
| Release binary32 word | `0xc3c88f74` | `0xc3c8b006` |
| Gap to conditional magnitude bound | 0.00527246 | 0.03081689 |

The script replays from normal PSS entry using Kieran’s high-speed opening and the [alternate east route](../east-charge/README.md) for 982. It reads the prior departure, camera and game tables, derives the intended direction and magnitude from each raw stick, predicts the air return and checks the actual first wall query and landing. Starting from that return, it computes the rotation, renormalization, slope acceleration, loss and signed release before playing the ground input. It checks the sign and both velocity components before the late clamp changes the stored slide components. It uses the ordinary backward air and very slippery steering branches for these specific examples, without changing Mario's state.

This is a replay validation of two instances. It does not prove that every charge satisfies the same conditions or that either release is optimal. The script uses the same Wafel Python and local movie as the [guide](../../docs/guide.md). Run from the workspace root in PowerShell.

```powershell
& $python -B "$pss/instrumentation/charge-conditions/verify.py" $movie
```
