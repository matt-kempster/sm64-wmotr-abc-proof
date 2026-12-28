# What if 1050 itself turns Mario toward Rory's corner?

[Offline calculator](pin_side_cases.cpp) · [Previous study](../../docs/before1050.md)

A final **1050** reflection can leave Mario on the road facing west and downhill if we supply the previous quarter. The problem is the very next step. Both wall checks push him east on 1050, so he misses 894 and leaves the braking strip. On the **west post**, he gets the desired direction right on the edge and drops off.

This is a finite geometry study. It grants first-person deceleration and an immediate change to braking after a reflection. It does not run an emulator, demonstrate either action through controller inputs or test a star pickup. The model uses [motion.h](../late-1042/search/motion.h) and [rory_strip.cpp](rory_strip.cpp). A held brake has to remain on 1220/1541 and reach +315.1 on 1541 at 1478 < X < 1481 and Z < −2785. Leaving that strip can still permit a different continuation.

## The side rail

The 1048/1050 normal has yaw +16445. For each of the 1,281 integer exit headings −25280 through −24000, the incoming yaw for an ordinary reflection is −8646 through −7366. None is glancing. That means the incoming speed must be negative for a positive exit. Mario moves east and downhill, with direction factors of at least +0.649681 on X and 0.674961 in magnitude on Z. With a positive incoming speed and facing already in the target interval the contact also passes the glancing guard, so the turn reverses his speed sign.

* **Whole movements.** On 1220/1541, start at X 1456…1508 and Z −2810…−2480, both by twos. For each target heading above by sixteens use the corresponding incoming yaw, with magnitude after deceleration in {281.75, 284, 288, 295.8, 302.343475, 310, 314}. None of the 2,541,294 movements reflected at the end. The earlier eastward steps carry Mario past the X range of the wall.
* **Give Mario just the last quarter.** Allow any X 1456…1463 by ones on the road. Choose starting Z so the proposed Z is −2810 to −2811 by tenths. Use every second exit heading in the interval, at magnitudes 281.5 through 315.75 by quarters. Of 7,784,304 grants, 562,654 turned at 1050 and 511,566 of those finished on 1220/1541. All 511,566 hit 1050 on the lower and upper wall checks of the next braking quarter and selected 1584. No sustained brake.
* **Even allow the two-wall push.** Supply the fourth-quarter proposal directly at X 1406…1456 by fives, Z −2834.01 down to −2859.01 by ones, Mario Y −1941.7073975, exit headings by sixteens and speeds 281.5…315 by quarters. Of those, 1,705,860 had paired 894 and 1050 pushes and turned on 1050. Projecting one step back using the strip grade put none on 1220/1541. Even granting the turn, none passed the first braking update. Of these, 1,172,602 were rejected for an upper-wall bonk on quarter four.

### Why a working first braking quarter need not work as a final turn

Take the proposed point from the earlier [successful shifted brake](../../docs/before1050.md#which-change-would-matter), X 1406.906738 and Z −2834.002686. To turn here on 1050 and leave at +304.923676 and yaw −25248, Mario would need to arrive at −304.923676 facing −7398. Projecting back one quarter with the strip grade gives X 1357.449, Z −2776.489, on the death plane.

If we supply the proposal anyway, the radius-50 pair lands Mario at X 1505.860 and Z −2760.568. Starting a fresh brake there changes the timing. The next four pushes are lower pair, upper pair, lower pair, upper pair. At the end of that fourth quarter 1050 counts as a non-glancing hit, interrupting braking. In the shifted brake the upper pair was the **first** quarter, so the fourth quarter ended on a lower pair instead.

## The west post

To test whether simultaneous pushes could turn Mario on the end of the post, set up just the final quarter on 1220/1541. Aim its proposed point at X 1405…1460 and Z −1770…−1618 by ones. Use the same seven magnitudes and sixteen-unit heading grid as the whole-movement test, with negative speed and incoming facing opposite in sign to the target yaw. The calculator processes both wall radii, including any additional contacts, and checks the floor.

Of 4,772,988 proposed tests from the road, 28,350 turned on 1687 and 28,350 on 1690 while retaining road support. None of these exits had X greater than 1456. All went airborne in the next deceleration movement and none sustained an immediate brake.

## Reproduce

Run from the PSS proof directory with the existing local surface table.

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_side_cases.cpp -o build/pin_side_cases
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_side_cases")
```
