# Cheaper finishes from positions reached after 1042

**Three controller routes from 982 reach 1042 and then positions that support an assisted 1189 turn, a T11 launch below 309 and a box-star pickup.** Each finish supplies speed and yaw once, **one or two updates after 1042**. The missing part is carrying the required motion out of 1042 without that intervention. The earlier [uninterrupted prepared turn](../late-1042/README.md) supplies motion before 1042 and launches at +329.896.

nim identified T11. Kieran developed the high-speed and T11 recordings.

## What the controller reaches

The JP [verifier](verify.py) uses the ordinary PSS spawn from the prepared castle approach, the [east charge](../east-charge/README.md) through sample 3584 and [three input sequences](inputs.csv) starting on 3585. Keep the stick neutral after the listed inputs. The recorded controller rows match with A released and with A held across entry.

| Route | 1042 sample | 1042 speed, yaw | Later sample | X, Z there | Actual speed, yaw there |
| --- | ---: | --- | ---: | --- | --- |
| low | 3693 | −293.095276, −11539 | 3695 | 1767.2123, −5638.4453 | −291.095276, −11539 |
| near | 3693 | −294.392120, −11471 | 3695 | 1772.1805, −5637.9678 | −292.392120, −11471 |
| first | 3696 | −290.095276, −17248 | 3697 | 1516.1984, −5382.0830 | −289.095276, −17248 |

Both low and near already reflect from 1189 at sample 3696 on the unmodified route. On near, this sends Mario west with X/Z velocity (−241.536, +163.002). The successful assisted turn sends him west with (−305.266, +69.042). The extra motion toward positive Z on the unmodified route takes him back toward 1042 and 1041.

## What was supplied in each assisted pickup

At the later sample above, keep position, action and floor. Set the two motion fields below once and use neutral stick through T11 with A inherited. The [observations](observations.csv) record the original and changed states.

| Route | Supplied speed, yaw | Extra magnitude | Yaw change | 1189 sample | T11 sample | Launch speed |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| low | −313.740021, −7617 | 22.645 | 3922 | 3696 | 3700 | +308.740021 |
| near | −313.975891, −7586 | **21.584** | **3885** | 3696 | 3700 | +308.975891 |
| first | −314.730011, −7617 | 25.635 | 9631 | 3699 | 3703 | **+308.730011** |

All three hit 903 and 1034 on the first quarter of the fourth update after 1189. The [continuations](finishes.csv) land on 1033 two updates after T11. The box reacts at offset 61, its child appears at 70 and Mario takes that same object at 173. The verifier checks the child's parent and the object used. The unchanged, speed-only and yaw-only variants all missed the pair over the nine neutral updates following each branch.

The search used the [static movement filter](../late-1042/search/README.md) to identify positions after earlier 1042 turns that line up with a 13-quarter approach from 1189. The game replay checks the selected examples. They give sufficient motions for these particular positions. They do not establish a minimum speed or heading change. The [direct ground-step minima](../../docs/t11-facing.md) concern just the last quarter into T11.

## Replay

Use the [guide’s PowerShell variables](../../docs/guide.md) from the workspace root.

```powershell
& $python -B "$pss/instrumentation/alternate-1042/verify.py" $movie
```
