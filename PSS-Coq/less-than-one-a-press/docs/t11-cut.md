# The corner that makes the later rebound work

A flight can cross the front of pillar 1393 on its east side, take a push from the back wall and rebound on 1417 at air quarter 133. A previous flight around the west side had to bounce [by quarter 132](t11-late.md). These are different paths.

**The first repeatable example on the east starts at +269.94000244140625.** This is a conditional finish in the static calculator. It assumes Mario is on the [small 1033 patch](t11-bend.md) at X 680.325562, Y −2348.81909 and Z −5775.39453, sliding along facing −13863 with stored slide yaw −14480. It leaves the problem of reaching that state from the PSS window with the right camera. See the [route report](t11-routes.md) for the latest speed results.

## Why the first attempt missed

The [comparison](../instrumentation/fast-reset/t11_cut.cpp) replays two sets of relative directions. Both use ground turn +4816, take off at +270.516449 and share their first 22 movements in the air. Air quarter 84 ends at X −4583.25146, Z −3251.27490. That leaves Mario barely east of the front and barely short of the diagonal. The next quarter crosses both at +263.820618, yaw −7320. The lower and upper wall tests both miss. That cut is the reason Mario can reach the back wall from inside the pillar.

After movement 22 the steering differs. Each path gets a push from 1402, a smaller one from 770, and its only rebound on the first quarter of movement 34. The paths look remarkably similar at the box, yet only one works.

| Check | First attempt | Successful continuation |
| --- | ---: | ---: |
| Sum of horizontal push lengths through the bounce | 99.927979 | 101.549804 |
| Additional pushes after the bounce | 0 | 0 |
| Z after movement 50 | 3402.00146 | 3424.08496 |
| Height above the selected floor | 498.860352 | 500.112305 |
| First integer Z that would exceed 500 at that X and Y, locally | 3414 | 3423 |
| Freefall begins on movement | Never | 51 |
| Distance to the target center after movement 59 | 109.547874 | 78.946391 |
| Early ground-pound pickup test | Miss | Pass |

Mario needs **strictly more than 500** above the floor when the next movement checks for freefall. In the first attempt the vertical shortfall of 1.139648 is the same miss as the 11.998535 of extra Z needed on the sloping road. The two trials have different X and Y, so their thresholds differ. Being inside the horizontal pickup disk helps only if Mario also has a suitable action. The [fixed comparison output](../instrumentation/fast-reset/t11-cut.txt) records every contact, including the body check before each movement.

## The raw inputs

The separate [controller calculation](../instrumentation/fast-reset/t11-clock.cpp) gives the ground stick (−125, −79) under the recorded camera. That produces +4826, in the same group of 16 angles as +4816. Several later directions change when rounded to actual stick inputs. Mario still takes the corner, spends 101.591307 on wall pushes and clears the height check by just **0.016602**.

The archived camera at descent update 60 is index 57 relative to takeoff. It supplies the angle used before movement 58. There is no archived camera for movement 59. At that point **all 4,096 full-stick direction bins work** in both versions of the successful continuation. The largest final distance from the center in the raw version is 84.204965, inside the 117-unit disk. This removes the dependency on the final camera angle only. The earlier camera sequence remains an input to the [raw test](../instrumentation/fast-reset/t11-clock-first.txt).

## Reproduce

With the [static tables](rail-all.md#reproduce-the-result) in place, run from the PSS proof directory in Ubuntu.

```bash
f=instrumentation/fast-reset
for name in t11_cut t11-clock
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/$name.cpp" -o "build/t11-static/$name"
done
cd build/t11-static
./t11_cut ../../instrumentation/fast-reset/t11-waiting.csv
./t11-clock ../../instrumentation/fast-reset/t11-waiting.csv
```
