# Can we get the missing 3.098 on floor 1244?

**The first slide on 1244 can't launch either of our two direct flights to Rory Coughlan’s corner.** Even granting Mario any speed and facing, he starts too low for the modeled flight with at most one ordinary rebound. A later launch from another floor, a second landing or a different source of lift could change that conclusion. The controller-only box star is still open.

[Floor 982 return](pin-feed.md) · [JP inputs](../instrumentation/fast-reset/controls1244.md) · [Earlier transitions](../instrumentation/fast-reset/approach1244.md) · [Slide calculator](../instrumentation/fast-reset/max1244.md) · [Rocq](../proofs/Climb1244.v)

## Why the old estimate came so close

The [earlier screen](../instrumentation/fast-reset/pin_feed_high.md) took the +277.783844 Mario actually has at the end of sample 3711, gave him the full downhill boost and added 0.25 for rounding. That made +282.200378. Subtract it from the airborne slide requirement of +285.298 and we get the familiar 3.098. The screen had already counted the slope in Mario’s favor.

On this road downhill is toward **negative Z**. Mario is moving at (+34.426579, +275.642303), almost straight uphill. The slide formula adds about −4.16655 to Z. The stick can steer a little and reduce the friction loss, but it can't reverse the climb in that update.

| What we allow on the update after 3711 | Result | Evidence |
|---|---:|---|
| Actual controller line | +276.783844, still decelerating on 1247 | JP replay |
| Let the slide run with the recorded velocity and any ordinary stick | At most +273.649994, a loss of 4.133850 | Exact Rocq maximum, attained by (46, 71) in the formula |
| Also choose the incoming heading at the same speed | +281.950378, stays grounded | Calculator |
| Choose a downhill heading at that speed and require immediate takeoff | +281.224243, goes east over 1652 | Calculator |

The [finite proof](../proofs/Slide1244.v) uses the observed camera and stored slide yaw, the floor normal and single-precision slide arithmetic. The [combined proof](../proofs/Climb1244.v) also bounds one ordinary slide’s gain by **less than 4.175** for any heading with incoming slide-vector magnitude 240 to 300, nonnegative forward speed up to 512, finite component magnitudes up to 512 and normalized stick strength from zero to one. This wider bound is deliberately conservative. Even a perfectly redirected vector of length 277.784 needs another 7.514 to reach 285.298. The vector stored by a different action could have a different length.

## What happened before 3711

We replayed Kieran’s opening and the floor 982 return from the castle, both with A inherited and with A up, without a fresh A press. C-up on 3627 preserves the return via 1140 → 1002 → 1015 → 1199 → 1192. After that last reflection Mario still has +303.784, facing +1310. He reaches 1244 on 3710. At the end of 3711 he's at (2132.719, −1289.375, 680.694).

* The first-person request keeps deceleration from checking the slide, walk, punch and crouch options. Every one of the 65,536 raw stick pairs on the next poll left the movement unchanged in each A history. Even the maximizing stick registers correctly. Without the lock, facing +1310 still selects stomach slide here. Rocq checks that reaching the butt-slide half of the slope takes at least **15,075 yaw units** of turn.
* Per A history, 480 late movement schedules and 5,120 button combinations with varied sticks failed to change the motion. Of 420 earlier variants, only the two with unchanged motion kept the high arrival. B with C-up on 3627 produced a jump kick with inherited A or moving punch with A up. Both sent Mario into a low slide instead. The flags finally cleared on 3718, after he left the road.
* Granting earlier access to the actions in the calculator helped speed in isolation. A slide kick from the flatter approach could reach +284.534 at Y −1424.583. All 40,960 jump-kick and slide-kick trials landed below −1301 on first contact. The single-turn sweep found 52,901 downhill-facing visits to 1244 at or above −1301, all with negative speed. These tests leave other action sequences open.

## Why a better turn alone won't solve it

The quarter-step that leaves the ground keeps the previous Y. A first-update takeoff can therefore climb on at most **three** of the four ground quarters. Allow one ordinary rebound from a probe no higher than takeoff and give every successful floor check 79.02 units of rise, including rounding. That buys at most 316.08. The highest vertex on floor 1244 is at −1244. Even starting two units above it gives **−1244 + 2 + 316.08 = −925.92** at best.

| Remaining flight to 1541 | Minimum launch speed | Minimum height of last support | Minimum starting Y under this model | Height missing even in the best case on 1244 |
|---|---:|---:|---:|---:|
| One rebound, stay in airborne butt slide | +285.298 | −906 | −1222.08 | 19.92 |
| Transfer to freefall, at most one rebound | +281.352625 | −559 | −875.08 | 366.92 |

The [backward calculator](../instrumentation/fast-reset/pin_feed_inverse.md) supplies the timing and target ranges for these two families. Rocq checks the implications of those ranges, the floor test bound and the JP and US mesh limits. It does not establish that every possible finish must use those ranges. The 19.92 is the **smallest** shortfall for the whole face under these assumptions. The recorded position starts lower still.

There is a separate distance problem for the 14 candidate rebound floors. They start at Z 4566 or farther, while 1244 ends at Z 779. Even ignoring 750 units near the arch and the ends of the trip, they require 2,850 units of progress. One departure and six more updates at 400 units each give only 2,800. This check depends on that timing and movement allowance.

**[Follow-up on the 14 elevated floors](rebound14.md)** The return from 982 and the supplied bounces that work reach different floors. The [direct launches from 1597](direct1597.md) miss the freefall window for the current landing. Keep the [finish-room approach](near-finish.md) and the route to 1510 separate.

The selected PSS discipline audit passed for `pss_speed_boundary` and `climb1244_checked`, including assumption checks and integration of 147 modules. Controller observations and calculator sweeps are separate evidence.
