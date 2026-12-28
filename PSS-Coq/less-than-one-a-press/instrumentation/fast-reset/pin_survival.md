# How slow can the brake be while staying at Rory’s corner?

**The smallest first-contact speed in the local braking calculator is +281.6334228515625.** This is a finite interval calculation for one continuous brake. It allows gaps between pushes, different timings, single-wall contacts and every controller facing. It still assumes Mario stays in the corner and keeps his facing while he brakes. The unrestricted gameplay minimum remains open.

The successful control comes from the [prepared entry](../../docs/pin-entry.md). The first braking update starts at +281.507232666015625 on the approach. After the speed gain, quarter four reaches both walls at +281.6334228515625 and yaw −24544. During the following 266 updates, Mario stays inside the local bounds after every movement quarter and every pair of wall checks before moving. He reaches +315.20001220703125. Controller access and a usable exit are separate requirements.

## Which cases does that exclude?

The [calculator](pin_survival.cpp) begins with the entire rectangle from X 1456 through 1506.1 and Z strictly above −2811 through −2759.9, using the C++ Float32 endpoints. In particular, it keeps the thin strip below −2810 where truncating Z can still select the road. Y is in [−1945, −1939], the range covering both road floors 1220 and 1541 here. The rectangle applies after the two wall calls, so the uncorrected point may go well outside it.

* Try every Float32 speed from +280 through +281.633392333984375 inclusive. That is 53,524 speeds. Start just before quarter one with speed already updated, or after any of quarters one through four. The starting point can be anywhere in the rectangle even if Mario missed the last contact.
* Group all 65,536 facings by the 4,096 pairs of movement coefficients. Each bin retains a possible glancing outcome if **any** of its sixteen facings can glance on either 894 or 1050. This can keep extra routes alive.
* Check whether Mario can stay through the start of an update at +283.1 or faster. **No interval survives.** He cannot reach +315.1 in the model if he cannot get this far.
* Starting one speed word higher at +281.6334228515625 leaves two possible boxes, after quarters three and four at the bin beginning at −24544. These are overestimates. Quarter four has the concrete control described above.
* Starting slower than +280 cannot skip the test. A continuous brake that reaches +315.1 must first cross +280. Each update from +279 through +284 adds exactly 4,135 steps of 1/32768. Below +279 the rounded brake operation is monotone and cannot jump to +280. All 4,135 possible speeds on the first crossing were also checked independently with arbitrary starting position before movement. None survived.

A second run drops the glancing rule entirely. Even granting another straight braking update after every steep upper hit, there is **still no survivor below the threshold**. At the threshold, quarter two joins the other two possible boxes. This is a check on whether the glancing rule affected the lower bound. It does not simulate a heading change or a new action after impact.

The result applies to fixed-facing, positive-speed braking on these two floors with the same grade and speed gain. It uses the existing calculator’s rule for leaving braking when the last upper contact is outside the glancing range. It allows changed positions and missed walls within the box. Leaving and returning, other floors, airborne movement, other actions, facing changes and contacts outside the stated height range still need separate treatment. This is not a Rocq proof. The [separate Rocq result](../../docs/pin-return-tests.md) concerns the very next quarter after a paired push.

## How does the calculation cover positions?

Keeping position intervals makes it possible to cover all starting points without trying each one individually. A surviving interval may combine impossible endpoints. Empty output rules out the whole input interval under the model. If a speed interval survives, the search bisects it down to individual Float32 speeds where needed. There were 25,744 interval evaluations in the ordinary run and 25,750 in the relaxed run, including the independent +280 crossing check. All assertions stay enabled.

The calculator checks the static surface table for the local range. Every proposed X and Z lies inside [1384, 1578] × [−2883, −2688]. Even the highest movement in the search fits. The checks bound each projected triangle edge at its four extreme inputs. Height tests and projection edges remove 1048 and 1051. At X ≥ 1405, 891 is out of range. Below that, 891 only pushes toward smaller X, and 1050 cannot reach. The lower 893 test can only matter left of X 1431, where it can push Z toward the road but cannot supply the missing X push. Its companion 894 covers the necessary lower face at X ≥ 1431 and the upper face at X ≥ 1405.

The branches use both calls at each quarter, lower radius 24 then upper radius 50. Before a new update, the order reverses.

* With X below 1456 the only local return needs a side push. With Z above −2810 the side face is out of range. With Z at or below −2810 a lone side push either starts too deep to keep the road or follows a missing end face. In the narrow strip where Z could still keep the road, the end face also catches whenever the side can help. A lone end push moves Z beyond the side projection and leaves X too small. Thus the surviving returns from X below 1456 use both walls in one call.
* Exact X 1456 also permits an end push without a side push when Z is above −2810. When X exceeds 1456 and −2811 < Z ≤ −2810, the search allows no push, an upper side push, or a lower side push followed by the upper one. A side push only decreases Z. Other uncorrected positions on the road side can move without hitting either wall.
* For paired pushes, both plane offsets use the uncorrected query. The calculator checks the end offset and the correction to exactly −2810 plus the radius over every Float32 Z in the query interval. It computes the Z effect of the side push from the extreme side offsets using the original rounded operations.
* For the X correction, let n and t be the positive X and negative Z components of the side normal and o the plane constant. In real arithmetic the corrected X is (1 − n²)X + n(r − tZ − o). Both position coefficients are positive. The calculator expands the endpoint bounds by 0.00024 in each direction before outward rounding. In this range, the two large intermediate Float32 results for the offset and the final X each cost at most 1/16384 of absolute rounding error. The small Z product costs at most 1/1048576. The offset addition, radius subtraction and push multiplication each cost at most 1/262144. Their sum is under 0.000197 and the normal has magnitude below one. Extra endpoint rounding in double precision fits within the remaining allowance.

As a regression check the program compares its enclosure to the ordinary wall functions at exact seams and sampled queries. All 172,992 sampled results that stayed inside the local rectangle were included. These comparisons check the implementation independently of the interval count.

## Reproduce

From the PSS project directory in Ubuntu-24.04, with the existing corner surface table, run

~~~sh
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_survival.cpp -o build/pin_survival
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_survival")
~~~
