# Can the floor 982 return stay in Rory’s corner?

Mario gets to the right place at +281.883850. By then he is heading **out**. He needs to go west and downhill for the promising brake. On sample 3707 he is going west and uphill, at (−212.595, +185.099) in X and Z, in first-person deceleration. On 3708 he falls. The camera request clears on 3709.

[Controller tests and inputs](../instrumentation/fast-reset/pin_return_inputs.md) · [Earlier speed result](pin-entry.md) · [Rory’s pin](rory-pin.md)

## What did actual inputs change?

For each A history, all 2,430 short movement sequences starting on 3627–3707 left that arrival and fall unchanged. None of 82,944 one-poll button and stick combinations changed motion or action on either of the two observed updates. On 3626, Z and C-up did start braking for 53,422 of the 65,536 stick pairs. All started backward. With the stick centered afterward, none reached 1220 or 1541 during braking. We have not excluded steering during those earlier brakes.

The [archive calculator](../instrumentation/fast-reset/pin_return_archive.cpp) looked at saved approaches and extensions of controller starts on 1220 and 1541. Across the two collections, 131,543 and 133,661 grounded observations respectively had speed magnitude at least 281.507232666. All were moving uphill. Negative speed reverses the direction of travel relative to Mario’s facing, so even a promising facing can be misleading.

A diagnostic grants immediate braking at positive speed, preserving position and speed magnitude. It tries 1,023 southwest headings at each of 182,103 distinct fast states. The smallest successful facing change among positive starts was 15,634 yaw units, from −8910 to −24544. The smaller 2,467 figure for a backward start requires reversing the speed sign as well. The [backward replay](../instrumentation/fast-reset/pin_backward_inputs.md) now reproduces the exact start, but every tested late controller sequence still falls. Reversing travel there costs about 166°. A separate early brake did reverse sign after wall 1212, with only +89.160 left. The diagnostic checks the charge only. A run to +315.1 still needs a usable release and a pickup.

## Could a much slower brake last?

**[The interval calculator](../instrumentation/fast-reset/pin_survival.md) now covers the entire local rectangle.** Its smallest first contact that can stay and charge to +315.1 is +281.6334228515625 for an uninterrupted forward brake at a fixed heading on floors 1220 and 1541. The check allows missed quarters, single contacts and all 65,536 facings. Even allowing steep upper hits to continue the brake did not lower the result. The spot checks below were earlier evidence. Changes of action or direction and routes outside the rectangle remain open.

At these speeds each update adds 4,135 consecutive Float32 spacings, or 0.126190185546875. The following are finite calculator tests using the existing 1220 and 1541 braking model. A failed continuation can mean leaving those floors or encountering a wall condition that ends the modeled brake.

* [First pair](../instrumentation/fast-reset/pin_phases.cpp). Try quarters 1–4, five headings from −24576 to −24512 in steps of 16 and seven depths per axis. For each quarter and heading, 16 combinations give a lower pair and nine give an upper pair. Use speed **at** that first pair. All 2,067,500 entries from +280 through +280.126159668 failed, as did all 2,067,500 from +281.507232666 through +281.633392334. One Float32 higher, +281.633422852 worked for 16 of 500 entries. All 16 had yaw −24544 and a lower pair on quarter four.
* [Headings](../instrumentation/fast-reset/pin_directions.cpp). At the fixed corner point (1479.999146, −1942.605347, −2786.164551), start **before** braking at each of the first 4,135 speeds from +280 and try 1,024 representative headings. Of 4,234,240 starts, 559 got as far as an update at +282 or faster. None reached +315.1.
* [Position ranges](../instrumentation/fast-reset/pin_boxes.cpp). At yaw −24544, use the first +280 speed band **after** the brake gain. Take the first proposed quarter from each of two X/Z rectangles, [1456, 1456.6] × [−2810, −2809.3] and [1479.6, 1480.05] × [−2786.7, −2785.95], each with two road heights. The calculator expands the proposal bounds outward, tests every Float32 point in them, then crosses all corrected positions with all 4,135 speeds. The 54,719,704 queries collapsed to 1,005 distinct corrected points and 10,993 distinct end-of-update continuations. None reached +315.1. The highest speed on a failed update was +282.640289307.

These tests do not give the unrestricted minimum. A slower arrival may involve different positions, other headings, changes of action or missed contacts. The best sustained first contact here remains the [prepared +281.633423](pin-entry.md).

## How fast must Mario come back after a push?

The [Rocq proof](../proofs/PinGap.v) lets the first wall query move anywhere in the corner. Suppose 894 and 1050 both push Mario in one wall test. How much speed does he need to get back far enough for both walls to catch him on the very next quarter-step?

| First test | Exact minimum for the next query | First query X, Z at a minimum | Next X, Z |
|---|---:|---|---|
| Lower, radius 24 | +135.28662109375 | 1431.869995, −2833.899902 | 1455.991333, −2810 |
| Upper, radius 50 | +281.8480224609375 | 1405.729980, −2859.979980 | 1455.980591, −2810 |

Both examples use yaw −24544. The lower bound uses just the two projection edges on the next quarter, X ≤ 1456 and Z ≤ −2810. The examples also pass both lower offset tests. At one Float32 step less, even the most favorable corrected Z gives −2809.999755859375 at this heading. That is beyond the end of 1050. The proof checks every JP and US direction table entry. It also shows that up to +135.32 after a lower push or +281.884 after an upper push, only the sine and cosine values for −24544 can work. The low four yaw bits can still matter to the game.

This covers finite, nonnegative speed on the common grade of 1220 and 1541. The first query is within X [1350, 1456] and Z [−2950, −2810], with both offsets in the same radius. Both normals use the original point. Only those two pushes occur before one ordinary ground quarter. The proof includes the Float32 operations and checks the source and mesh facts. Full height and floor selection for arbitrary inputs remain outside this theorem. The [calculator cross-check](../instrumentation/fast-reset/pin_gap.cpp) starts at the two supplied queries with Y −1942.6053466796875. Both lower tests on the next quarter succeed on 1541. Both one-step-slower controls miss the pair and select 1653.

For the actual +281.883850 arrival, keeping yaw −8901 makes the next pair impossible under these assumptions at **any speed from 0 through +512**. The Z component points uphill. Giving Mario braking while keeping that heading would still leave him short. Look for a change in travel direction before the fall.

The limits apply to the quarter **after** a push. The prepared +281.633423 first contact can miss later contacts and build speed in between. It has a lower first pair, then gaps. These limits cannot rule out a slower start with gaps or a different collision sequence. Nor do the two examples establish that Mario can charge or collect the star from those queries.

The PSS audit passed with all 136 modules connected to the main theorem. The main result uses six permitted foundations and the new result uses four. To check them in Ubuntu, run the project pipeline.

~~~sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PinGap pin_gap_checked
~~~

## Reproduce the calculations

From the PSS project directory with the existing corner geometry, run the three finite tests and the two-quarter cross-check. Keep assertions enabled. The archive diagnostic also requires the saved rory-access/pins and return_bank.h input collections.

~~~sh
p=$PWD
for name in pin_directions pin_phases pin_boxes pin_gap
do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include "instrumentation/fast-reset/$name.cpp" -o "build/$name"
  (cd ../../../build/pss-tyler/corner-study && "$p/build/$name")
done
~~~
