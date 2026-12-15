# Earlier takeoff via wall 1190

**Open from floor 982.** Controller inputs can put Mario at the exact position for an earlier launch. They also make him touch 1190 and 1189 on the next update. His speed and facing there are wrong. Supplying just those two fields leads through nim’s T11, a fast landing on 1033 without a ground pound, and pickup of the star from the box. The working finish uses inherited A. No tested controller-only line completes it.

nim identified T11. Kieran made the reference T11 and high-speed recordings. These are JP Wafel experiments and static calculations outside Rocq. They start with the castle approach prepared, the usual PSS window entry and idle spawn, and the [floor 982 charge](../east-charge/README.md) through sample 3584. Samples count inputs on that replay. A is either up throughout or held from before the warp. No new A press occurs inside PSS.

## A working position after 1042

Use the `positive` controller prefix with the stick at 3621 changed to (−119, 111), keeping its buttons, and C-up at 3626 with (−14, −41). Center after 3627. This is start **30480** in the [seeded sample](../air-1044/starts.py). Mario turns on 1190 at 3690 and on 1042 at 3693. At **3695** he is decelerating on floor 1508 at **(1781.313110, −2262.933350, −5630.579590)**. The following four replays share that position and history. Signed speeds are the forward-speed field.

| Change after sample 3695 | Speed | Yaw | Result |
| --- | ---: | ---: | --- |
| None | −293.660492 | −11479 | 1190 and 1189 at 3696, then back to 1041 at 3699 |
| Speed only | −314.726593 | −11479 | Returns to 1042 and 1041 at 3699 |
| Facing only | −293.660492 | −7505 | Correct departure yaw −14145, pushed by 1037 and 1038 at 3700 |
| Both | −314.726593 | −7505 | Paired 903 and 1034 push at 3700, rail landing at 3702, pickup at 3873 |

The last case needs **21.066101 more speed magnitude and +3974 yaw units (21.830°)**. At 3696 the unmodified and successful runs even have the same wall order, 1190 → 1189 → 1190 → 1189. They finish that turn roughly 118 units apart, facing −10171 and −14145 respectively. This is one turn on two triangles of the same wall. The last push is on 1189.

| Sample | Successful continuation with the supplied motion | Speed |
| ---: | --- | ---: |
| 3696 | Finishes the turn at X 1894.764, Z −5809.908 | +313.726593 |
| 3699 | Last grounded point on 1510 at X 993.331, Z −5614.735 | +310.726593 |
| 3700 | First quarter, 903 → 1034, airborne at X 920.446, Z −5598.656 | +309.726593 |
| 3702 | Lands on 1033 at X 692.595, Z −5775.495 | +307.754913 |
| 3703 | Airborne butt slide | +305.636383 |
| 3758 | Reaches the box at X −6487, Z 5748.922 | +245.596939 |
| 3759 | Single Z tap to attack the box | 0 |
| 3761, 3770, 3873 | Box breaks, its star spawns, Mario uses that same child in action 0x1904 | 0 |

This gets airborne 14 updates earlier than [the previous corner route](../air-1044/README.md). There is no Z input between the turn and the box. The earlier takeoff comes from **getting the paired push on the road**. Trying to steer back later from the old freefall misses the rail.

## How precise is the approach?

[The local replay](window.py) tests the same position, history and 58 sticks as 30480 with inherited A. For each of 131 yaws from −7570 through −7440 it tries speed magnitudes 313 through 316.96875 in steps of 1/32. Of 16,768 combinations, four get the pair at 3700 and land on 1033 at 3702. All four collect the box star. They use yaw −7505 and magnitudes 314.71875, 314.75, 314.78125 and 314.8125.

At that yaw the finer check covers **every binary32 magnitude in [314.625, 314.875]**. The spacing is 1/32768 here. Exactly **4,552** consecutive values work, from **314.6961669921875 through 314.835052490234375** inclusive (numerators 10311964 through 10316515). With `--all`, the script verifies the box break, exact child and pickup for every one. The other 3,641 miss the specified launch. At the slower endpoint the controller speed gap is **21.035675**. This interval is specific to one point, yaw, camera, timing and input sequence. No minimum for all of T11 follows.

[The one-variable checks](sweep.py) start from the unchanged 3695 state, with inherited A and centered inputs. Among all 65,536 yaws at the reached speed, 15,888 reverse sign into positive deceleration on 1190 or 1189 immediately, including 10,128 touching 1190. At the reached yaw, all 19,329 magnitudes from 250 through 401 in steps of 1/128 give that turn, including 13,465 touching 1190. None of those turns leaves deceleration over the next six updates. The tests do not cover later turns, other actions or altered starting positions.

## Other working approaches

[Arrival verifier](arrivals.py) · [Recorded states and controls](arrivals.csv) · [Stick sequences](sticks.csv)

Each row begins at a controller-reached point. Supply only speed and facing after the indicated sample. The JP verifier compares both changes separately and together. Each combined change gives a box-star pickup with inherited A. Keeping A up and replaying the same inputs reaches 1033 but misses the box. A different 0× finish remains open.

| Start | Sample | Reached speed and yaw | Supplied speed and yaw | Turn | T11 sample | 1033 speed | Pickup |
| --- | ---: | --- | --- | --- | ---: | ---: | ---: |
| 30480 | 3695 | −293.660492, −11479 | −314.726593, −7505 | 1190 and 1189 | 3700 | +307.754913 | 3873 |
| 22450 | 3700 | −283.619263, −17962 | −316.366486, −7538 | 1041 exit to 1190 and 1189 | 3707 | +307.393890 | 3880 |
| 9284 | 3716 | −271.453369, 28208 | −313.979767, −7601 | 1190 and 1189 | 3721 | +305.249634 | 3894 |
| 10860 | 3689 | −297.660461, −18701 | −363.941956, −8146 | 1190 alone | 3693 | +358.306091 | 3866 |

The last row takes only 11 ground quarters after the turn and lands one update after T11. The others use 13 quarters and land two updates after T11. [An initial prepared test](assisted.py) also gets the 1190-only finish from the older corner history by changing position on 1508 as well as speed and facing at 3709. It lands at +358.308289 and collects at 3886.

## Why changing the old takeoff was insufficient

[Controller inputs](verify.py) · [Measured turns](controller.csv) · [Local geometry and one-coordinate experiment](geometry.py)

On the old approach through 1190 → 1037 → 1190, the upper wall query on the second quarter of sample 3714 narrowly misses the wall. Let d be the signed plane distance shared by 1034 and 1038. The contact boundary on this side is −50. Two controller runs have the same yaw −5840 and adjacent binary32 speeds at 3627, with slightly different positions.

| Input line | Speed at 3627 | Query d at 3714 | Outcome |
| --- | ---: | ---: | --- |
| Original corner | −359.602600 | −50.343262 | Unpushed freefall, +272.603 |
| Edge | −359.576172 | −50.000488 | Unpushed freefall, +272.576 |
| Inside | −359.576141 | −49.999023 | 1038 pushes Mario onto 1511 at −272.576 |

In a separate assisted check, subtract k/2048 from Z alone at 3713 for k from 0 to 1024. The first 801 values give unpushed freefall. At k = 801, d rounds to exactly −50, and all 224 values from there give grounded 1038 contact. The two A histories agree.

The geometry calculation explains the abrupt change. For the specified unpushed exits at X 919–993, Y −2370 to −2352 and Z at least −5614, an ordinary upper query covering both triangles implies d below −49.9 with the stated tolerance. For the original facing and speed the next freefall quarter decreases d by at least 51.6008 under the steering bounds. Even the whole 1033 projection requires d at least −96.90075 in the integer floor test. Mario passes it in that first quarter. The check assumes ordinary wall coverage, bounded rounding, unchanged action, no wind or extra movement, and continued travel away from the plane within the local window. It does not exclude later returns from outside it.

The neighboring 1191 route takes off on 3708 at −279.817 but moves toward increasing Z. Across five inside-road freefalls, 81 held sticks and 11 B choices (no B or one tap on updates 1–10), neither A history gives the pair or a 1033 floor reference within ten updates. The [outer routes](outer.py) get airborne as early as 3699 via 1191 or 3700 touching both 1190 and 1191. These leave on the far side at X above 1685 moving east, away from the rail. The same 891 continuations on each of three outer routes and both A histories also miss.

## Static searches and remaining problem

[The fast42 approximation](screen.cpp) varies the magnitude numerator at 3627 from 11661602 through 11858210 by 128 and yaw from −8192 through −4096. Among 6,297,089 trials, 1,788 first exits before or at 3750 are inside X (600, 1400) and Z (−6000, −5100). Of those, 899 follow 1190 and 889 follow 1191. None has a push on the exit quarter. The finer 16,385 trials at yaw −5840 produce 2,394 exits there, all after 1190 at 3714 quarter two. The approximation varies speed and yaw independently of the controller. Only the separate JP runs establish actual inputs.

[The position search](join.cpp) starts from 40,854 distinct controller departures and follows the static deceleration model up to sample 3750. It tries new motion at negative-speed points of magnitude at least 246 near the turn. It aims at the paired push 11, 12 or 13 quarters after the turn. It returns the first modeled pair and 1033 landing per successful point. Of 2,544 returned cases, 17 touch 1190 and take 13 quarters. Start 30480 has the smallest speed adjustment among those 17. A separate 14–15 quarter search down to a starting estimate of 245 found no result. These are heuristic searches with geometric filters and discrete air steering. They can miss solutions.

[The preceding turn search](prior.cpp) records 3,648 negative departures on 1041 and 369 on 1042. Zero of those 1041 departures and 72 of those 1042 departures turn on 1190 or 1189 as the next reflection within three updates. Allowing new speed and facing at the previous turn finds the 22450 example. It needs 32.747 more speed and a larger angle correction than 30480.

**[Follow-up before 1190](../before-1190/README.md).** At the exact 30480 position and yaw −7505, the last nine ordinary ground quarters force a drop over 108 units in the static reverse check. A shifted approach from 1041 carries the requested velocity through to pickup with assistance. Repeating the original route’s 68 one-unit deceleration losses from sample 3627 to 3695 would require at least 382.696167 magnitude at 3627 for the measured interval, compared with 361.660492 reached. The yaw must also change. This arithmetic is conditional on preserving that loss schedule. The [1042 projection result](../../docs/transport-1042.md) concerns uninterrupted approaches. Here motion is supplied two updates after 1042.

## Reproduction

From the workspace root, use the [guide variables](../../docs/guide.md) and [surface dump](../late-1042/search/README.md). Keep the movie, game data, binaries and large search outputs local.

```powershell
$study = "$pss/instrumentation/air-1190"
$out = "build/pss-tyler/corner-study"
& $python -B "$study/verify.py" $movie
& $python -B "$study/outer.py" $movie
& $python -B "$study/geometry.py" $movie
& $python -B "$study/assisted.py" $movie
& $python -B "$study/arrivals.py" $movie
& $python -B "$study/sweep.py" $movie
& $python -B "$study/window.py" $movie --all
& $python -B "$study/../air-1044/starts.py" $movie "$out/air-starts"
```

For the static searches use Ubuntu-24.04 at the workspace root.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/air-1190
out=build/pss-tyler/corner-study
for tool in screen join prior; do
  g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$study/$tool.cpp" -o "$out/1190-$tool"
done
cd "$out"
OMP_NUM_THREADS=5 ./1190-screen 11661602 11858210 128 -8192 -4096 > 1190-broad
./1190-screen 11775266 11791650 1 -5840 -5840 > 1190-local
./1190-join < air-starts > 1190-direct
./1190-join later < air-starts > 1190-later
./1190-prior < air-starts > 1190-turns
./1190-join prior < 1190-turns > 1190-earlier
```
