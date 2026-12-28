# How slowly can Mario enter Rory’s guardrail pin?

**[The newer sustained-entry check](pin-sustain.md)** covers all headings and starting positions within the local braking model. Its first-contact minimum agrees with this example. The new Rocq result extends the +282.642944 four-pair threshold beyond the particular quarter-two point used here.

Start a little way uphill with the brakes already on. At **+281.507232666015625**, Mario slides into the corner on the fourth quarter of his first movement. He misses some of the next wall contacts, spends seven updates ending on floor 1220 and then settles into the same alternating wall pushes used to build speed in Rory Coughlan’s recording. With A inherited he reaches **+315.20001220703125**. The initial position, action, speed and facing are supplied. Reaching that approach from the window and collecting the box star from this charge are both open.

[Route report](t11-routes.md) · [Rory’s original approach](rory-pin.md) · [Rocq proof](../proofs/PinEntry.v) · [Calculator](../instrumentation/fast-reset/pin_window.cpp) · [JP comparison](../instrumentation/fast-reset/rory_minimum.py)

## Which speed should the controller search target?

| Moment | Signed speed | What the JP comparison shows |
|---|---:|---|
| Before braking update 1 | +281.507232666015625 | Floor 1541, X 1652, Y −1925.444091796875, Z −2614, yaw −24544 |
| First contact | +281.6334228515625 | Quarter 4 of update 1. Wall 894 pushes first, then 1050. |
| Update 2 | +281.759613037109375 | Two paired pushes. Mario ends on floor 1220. |
| Updates 3 through 8 | +281.885803 to +282.516754 | Three pairs each time. The fourth quarter misses both. |
| Update 9 | +282.6429443359375 | Four pairs. Mario ends back on 1541. |
| Update 267 | +315.20001220703125 | Still in braking on 1541. |

The controller search should favor a **band** over its fragile lower endpoint. At this exact start and yaw, every speed from +282.39056396484375 to +283 inclusive worked in the calculator. That is a much larger target than the first interval. In both cases the approach is diagonal, moving toward decreasing X and Z. Entering in first-person deceleration changes the outcome. The [controller approach at +118.178](../instrumentation/pin-access/README.md) reaches both walls once and then loses 894.

Choose the point where you measure the speed before comparing routes. A separate calculator run starts four updates farther uphill at X 2263.537598 and Z −2009.322754 with just +281.128662 at the same yaw. By the time it gets its first paired push on update 5 it already has +281.759613. It also charges to +315.200012. The slower displayed start there costs **more** speed at the first contact.

## What Rocq establishes

The result concerns the last two quarters of the ninth braking update. At the end of quarter 2 the calculator places Mario at X 1479.998779296875 and Z −2786.138671875. Starting here, he needs the radius-50 wall test to push him off the end and side of the rail, then needs to come back far enough in one quarter for the radius-24 test to catch both again. If he cannot reach Z −2810 at that second query, the long wall runs out.

* With this exact starting X and Z, the minimum speed for the specified two-quarter geometry is **+282.6429443359375**. At the working speed the last proposed Z is exactly −2810. One Float32 below, it is −2809.999755859375 at the same yaw. The proof checks all directions in the JP and US tables. It bounds the two displacements with rounding included, then checks 1,408 consecutive Float32 values below the threshold in the one surviving direction. It does not assume that faster always works.
* The result also gives a wider necessary condition. At any starting X in [1479.6, 1480.05] and Z in [−2786.7, −2785.95], this particular radius-50 then radius-24 contact needs **more than +282.6**. The proof assumes the floor 1541 grade, positive travel at the same speed and facing on both quarters, no intervening corrections, and the stated contact windows. It uses the generated wall coefficients, the two offsets at the same point, the upper pushes, both sets of radius checks and the near edges X ≤ 1456 and Z ≤ −2810 at the second query. These are necessary horizontal tests. The replay separately checks actual heights, other collisions, floor selection and actions.
* Work backward through the two rounded brake operations used on 1220 and 1541. For the **same quarter-2 point and timing**, the least incoming speed before nine such updates is +281.507232666015625. With eight remaining it is +281.6334228515625. The proof checks that the immediately smaller Float32 falls short and that the speed recurrence is monotone on the relevant range. It also checks the 267-update speed arithmetic. It does not derive the first eight updates’ positions from the game or claim all routes must use that point or timing.

## How close is the route from floor 982?

At [sample 3707 on the floor 982 return](../instrumentation/fast-reset/rory-access.md), Mario has +281.884 near both walls on floor 1541. That is slightly faster than the first paired contact here. He faces −8901, however, and is in first-person deceleration. The new entry faces −24544, a difference of 15,643 yaw units or about 86°. Speed alone leaves out almost a quarter turn and the change to braking. Compare the approaches **before** the rail, since the ordinary flat-road diagonal approach also has a [geometric restriction](rory-pin.md#can-a-fixed-braking-angle-get-in-and-stay).

## Why a single number can mislead

The calculator tested **every one of 425,985 binary32 speeds** from +270 through +283 inclusive at that road position and yaw. It found 23,152 that reached +315.1 in the corner band on 1541, split across eight intervals. This is a search of the two-floor braking model. The JP checks below use a smaller set.

| Start of successful interval | End | Count |
|---:|---:|---:|
| 281.507232666015625 | 281.509429931640625 | 73 |
| 281.633422851562500 | 281.649200439453125 | 518 |
| 281.759613037109375 | 281.775390625000000 | 518 |
| 281.885803222656250 | 281.901580810546875 | 518 |
| 282.011993408203125 | 282.027770996093750 | 518 |
| 282.138183593750000 | 282.153961181640625 | 518 |
| 282.264373779296875 | 282.280151367187500 | 518 |
| 282.390563964843750 | 283.000000000000000 | 19,971 |

All 73 speeds in the first interval succeeded in the prepared JP comparison. At +281.5072021484375, one step below, Mario falls off on update 9. At +281.50946044921875, one step above, he gets knocked backward on update 2. Holding the lowest successful charge and trying Rory’s unchanged B stick and subsequent inputs on each of 58 updates between +308 and the first reading above +315.1 produced no box break or pickup.

Touching the corner, staying there and **using** the speed are three different tests. A supplied +46.900002 already at the pin can hold until +282.513031 and still fall out. A different supplied +288 approach at yaw −24368 has a demonstrated pickup. The original +295.8 is another successful example. Earlier or later entry, other patterns of contact and different movement actions remain open. No global minimum follows.

## Reproduce

From the PSS project in Ubuntu-24.04, use the existing JP surfaces.

~~~sh
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_window.cpp -o build/pin_window
p="$PWD"
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_window" sweep)
~~~

For the JP replay, run from the workspace in PowerShell with the same local files as the [original comparison](rory-pin.md). Rory supplied the pin recording and Kieran supplied the opening. The brake state is initialized once for each trial.

~~~powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$b = 'build/pss-tyler'
& $jp -B "$p/instrumentation/fast-reset/rory_minimum.py" "$b/rory/pin.st" "$b/rory/pin.m64" "$b/into1044/fast44.m64"
~~~

The PSS audit passed with 135 of 135 modules connected. The main theorem uses six permitted foundations and the entry theorem uses four. From the PSS project in Ubuntu, run the selected audit.

~~~sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PinEntry pin_entry_checked
~~~
