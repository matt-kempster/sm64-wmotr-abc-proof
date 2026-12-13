# One update before wall 1189

The target is sample 5 of Kieran’s T11 recording. Mario is decelerating at (1804.984375, −2263.715332, −5673.717285), facing yaw −7734 with signed speed −337.845001220703125. His stored horizontal velocity is (+228.41453552246094, −248.92979431152344). Wall 1189 reflects him on sample 6. At T11, both rails push him in the same quarter-step on sample 9 and he lands on sample 10. nim identified this overlap. Kieran developed the reference and speed-buildup files.

## Controller-only approaches

The zero-A replays use the ordinary PSS spawn in Kieran’s speed-buildup recording. Each of the five archived runs hits wall 1189 on the update immediately after its measured approach. The backward approach on US sample 2121 is 106.56 units from the target, with incoming (+199.187, −172.354) and signed speed −263.403. The forward approach on US sample 2106 is 68.17 units away with (+207.112, −194.180) and signed speed +283.904. Its next update finishes 0.218 units from the reference bounce, traveling at −282.904. Neither run produces the paired rail contact. [Five US approaches](west-stock-us.csv) · [Controller changes](west-inputs.csv) · [JP verifier](replay-west-inputs.py)

In the held-A search, Mario reached (1797.873657, −2264.104248, −5669.424316) on US sample 2098. This is 8.31524 units from the target at signed speed −291.844482, facing −29935. His horizontal velocity was (+78.270020, +281.152985), taking him away from the intended bounce. The US starting state carries the previous A-button bit into the castle warp. The JP verifier carries held A through the ordinary warp from a prepared position outside the castle window. Both enter at the normal PSS spawn and use controller inputs throughout the level to reach sample 2098.

A zero-A search evaluated 50,000 proposals and retained 23,844 distinct decelerating starts. Of these, 7,431 had a sign-changing bounce on wall 1189 and 5,134 did so with negative incoming speed. A second search allowing either sign evaluated 35,000 proposals, retained 16,433 distinct starts and found 4,532 such bounces. A separate search sampled 22,878 starts, of which 793 reached that bounce. The held-A search evaluated 61,000 proposals and retained 31,054 distinct starts. None of the recorded continuations linked the buildup to the paired contact at T11. The search sets can overlap. These counts describe the input families tested.

## Held-A finish from the reached position

Reload the controller-reached sample 2098. Supply only Kieran’s signed forward speed and facing yaw once. Keep all other game state, including position and action, and use controller inputs for the entire finish. The replay branches with neither value supplied, speed alone or facing alone all miss the pair on the scheduled update. Supplying both gives this sequence.

| Stock US sample | Observation |
| ---: | --- |
| 2098 | The observer still reads the prior (+78.270, +281.153) velocity components immediately after the two values are supplied. |
| 2099 | The next update applies the usual one-unit slowdown and recomputes (+227.738434, −248.192978) for its first quarter-step. Wall 1189 reflects Mario at (1881.94934, −2254.76538, −5831.61621) with speed +336.845001. |
| 2102 | On quarter-step 4 the upper wall query first contacts face 903 and then face 1034. Mario enters freefall at +333.845001. These are Wafel surface indices 220 and 351. |
| 2103 | Stick (36, −51) produces a freefall landing. Kieran’s original landing stick (104, −56) misses from this slightly different departure. |
| 2159 | The finish box enters action 3, its hit state. |
| 2168 | A spawned star appears with the finish box as its parent. |
| 2274 | Mario’s used object is the same child star (US address 0x8033ec48) and he enters ACT_FALL_AFTER_STAR_GRAB. The save already has 120 stars. The parent and used-object checks identify the pickup independently of that counter. |

The stock control uses the same starting state and full controller sequence with the two original Mario values preserved. The box stays intact before Mario returns to the castle. A is held continuously and no new A press occurs in PSS. The JP simulation agrees with the stock US pickup and its timing. In the control the JP host continues tracking the fall after the last US PSS sample (2215). The castle return at 2274 is a US observation. [US finish and matched control](held-route-stock-us.csv) · [US quarter-steps at 1189 and T11](held-contact-stock-us.csv) · [Controller changes](held-route-inputs.csv) · [JP verifier](replay-held-finish.py)

## Independent tests of speed and position

An [A-released replay onto the chute](moving-vector.md) reaches the exact incoming velocity on a wall-free movement update with horizontal displacement (+227.638, −248.082). The next update enters sliding and two updates later signed speed is −97.316. All 200 tested combinations of 25 sticks with B, Z and C-up entered a butt slide. The tested continuations had speed magnitude below 100 two updates after the match. The [finish-room vector replay](exact-room.md) matches both components exactly with controller input against wall 733. The [upper-wall replay](speed-and-upper-wall.md) contains a two-input change that matches the signed speed on the uphill return with a different heading. It also gives a prepared starting point upstream that reproduces the incoming vector within one X-coordinate float step of Kieran’s target, followed by wall 1189, both T11 contacts and a landing.

For the upper-wall route, test the approach to surface 1186 at (2050, −2173.18, −4647.67), signed speed −343.845 and facing yaw −11826. The missing controller-only segment connects the buildup to that prepared approach, or to another state that gives the successful incoming motion near 1189. The complete box-star finish above was verified from the held-A approach with the two supplied values.
