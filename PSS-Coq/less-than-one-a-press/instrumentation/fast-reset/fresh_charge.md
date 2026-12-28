# Is there a braking charge right beside T11?

**We found no stationary hold that points straight into the working 1510 launch.** This is a local calculator screen. The two [JP controller comparisons](fresh_charge_jp.py) also show why a log containing both 1037 and 1042 can mislead.

## Which wall pairs could cancel the braking motion?

The [calculator](fresh_charge.py) selects static floor triangles whose bounding boxes overlap that of 1510 when expanded by 500 on each horizontal axis and 450 vertically. Of 31 floors, 29 have positive downhill braking gain according to [the existing model](../../docs/charge_sites.py). Even the best of the 31 gains about 1.228 per update. The rail tops 1176 and 1177 lose about 0.118 and 0.135 even downhill.

The screen looks for a quarter-step whose horizontal correction can cancel nearly all the forward motion at speed magnitude 304 to 512. It uses real-valued polygons and Float64 arithmetic with the extracted JP and US static mesh. The travel direction must be downhill. This includes the negative-speed case where Mario faces uphill. Upper contacts can pass if any candidate last wall meets a relaxed glancing test. Every eligible combination below uses the lower walls alone.

| Filter | Floor and wall combinations |
|---|---:|
| Common input possible, with an upper wall or multiple lower walls | 13,215 |
| Corrected position near the floor triangle | 1,871 |
| Projected wall triangles include the query heights | 207 |
| Downhill and glancing conditions | 58 |
| Enough correction for at least 304 speed | 8 |
| Also aiming within 2,640 yaw units of −14400 | 2 |

The eight survivors are 1497 with 1030/1031 or 1030/1035, 1499 and 1621 with 1186/1187, 1504 with 1034/1038, 1510 with 1037/1042, 1514 with 1044/1045 and 1516 with 1041/1045. They are candidate combinations only. Coplanar triangles can require an extremely precise shared-edge contact.

On 1510 the only candidate has both wall normals pointing in the same direction. Cancelling motion along that axis takes travel yaw near **−9104**. That misses the test interval of −17040 to −11760. The interval covers the earlier successful direct departures. It is not a necessary interval for every finish.

Only **1514 and 1516** survive the yaw test. Both lie at Z ≥ −5309, while the working touchdown is near Z −5614. The candidate walls push toward negative Z, so cancelling those pushes requires movement toward positive Z. Continuing straight at that heading takes Mario away from the touchdown. A turn or further collision would be needed. The [1155/1195 hold on 1466](../../docs/brake-holds.md) passed the unrestricted screen as a control.

## Controller comparison

The [floor 982 routes](ground_982.py) labelled 6828 and 44 pass over 1510 at +313.283905 and +311.465088 on poll 3677. Each reports both 1037 and 1042, yet neither produces consecutive pushes within one quarter at the same query height and corrected coordinates. They are in deceleration, not braking. The controller runs therefore give no evidence of the local charge.

## Scope and reproduction

For the selected floors the initial lower query is allowed 132 units of horizontal padding. Candidate vertical walls use 180 and 520 units of horizontal padding for the lower and upper checks, with up to six lower pushes. At one common query point each vertical wall gives an affine correction. Clip the possible query region to the wall planes, projected triangle edges, corrected support and direction. Take the largest correction norm at a vertex. The screen allows 0.1 unit at the wall query, 2.1 on the floor projection, 3 vertically, 2 in directional projections and 1.6 additional units of displacement when estimating the speed ceiling. These are calculator tolerances aimed at near-stationary holds, not a formal account of game rounding. The screen allows omitted contacts and ignores headroom. A cap on an individual quarter cannot exclude alternation across several quarters, drifting holds, changed action or a different wall set.

Run from the workspace root.

~~~powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
python -B "$f/fresh_charge.py"
& $jp -B "$f/fresh_charge_jp.py" build/pss-tyler/into1044/fast44.m64
~~~
