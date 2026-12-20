# Fast landings from the floor 982 return

**Mario can leave the chute mouth in freefall and return to the road on the next update at −372.886932.** The next action on both sides was always a grounded butt slide in the tested two-poll sequences. Mario had one fast movement before his speed magnitude fell below 100. There was no second walk or airborne slide in those sequences.

The [JP replay](air_landing.py) runs from normal PSS window entry after the castle setup. It uses the [982 charge](../east-charge/README.md) through sample 3584 and saves complete controller histories for branching. Run `air_landing.py <path-to-fast44.m64>` with the Wafel Python runtime. Kieran made the original high-speed and T11 recordings. nim identified T11. The two A histories, held across entry and released throughout PSS, gave the same results on the ten departures below. Counts are **per history**. All speeds are signed forward speeds unless stated otherwise.

## Returning to the road

Use the named [controller route](../air-1044/starts.py) from 3585 with the two specified stick edits, keeping the other buttons. After C-up, use (0, −120) without C-up for one poll, then center through the drop. The final stick in the table is the best observed air input on the following poll.

| Route and row | First edit | C-up | Freefall | Returns out of 65 | Fastest landing |
| --- | --- | --- | --- | ---: | --- |
| tight 7716 | 3603 (123, 18) | 3607 (0, −120) | 3614 at −373.750885 | 29 | 3615 (−23, 118) → 782 at −372.886932 |
| via1135 5297 | 3602 (100, 15) | 3607 (8, −29) | 3614 at −373.492462 | 26 | 3615 (−23, 118) → 782 at −372.629730 |
| via1136 1989 | 3603 (−13, −109) | 3612 (16, 33) | 3619 at −371.217468 | 27 | 3620 (46, 111) → 778 at −370.349487 |

The air inputs were center and 32 evenly spaced raw stick directions at each of radii 38 and 120. The 113 nonreturns were still in freefall on that poll. Their later outcomes are open.

For each of the 82 immediate returns, the replay tried zero through three polls at (7, 0), then six aims with or without C-up. None of the 3,936 attempts walked on the aimed update. The same test on the earlier **inherited-A** [flat lip control](controller_starts.py) landed on 1790 at −356.818359 on 3634 and yielded 12 walks in 48 attempts. All 12 came after three neutral polls. C-up with (127, 0) gave −355.718353 at yaw +950 on 3638, then −354.718353 in deceleration.

For a separate airborne slide test, each immediate return got the first two polls of the [30 movement sequences](controller_transitions.py) and the 65 sticks followed by center. Some sequences share opening polls. In all 7,790 trials, the slide input bit was set on the first update and Mario remained in butt slide for both updates. First speed magnitude was at least 306. The highest second magnitude was 99.047684. For example, from 7716, (−15, −35) landed at −371.079956, (7, 0) slid at −362.726532 and (−34, −128) slid at −95.105408.

## Later departures after wall turns

Each row below got the same 65 sticks, held until the action changed or 52 updates elapsed. The replay verifies the last wall push on each speed reversal, the departure speed and yaw, and that both first-person bits clear on the next poll.

| Last turn | Drop | Speed | Yaw | Result for all 65 sticks |
| ---: | ---: | ---: | ---: | --- |
| 783 | 3662 | −326.083801 | +5354 | Still in freefall |
| 1140 | 3670 | +318.883850 | +13004 | Backward air knockback |
| 1066 | 3679 | −308.383759 | +9066 | Still in freefall |
| 1019 | 3680 | +308.883850 | −27644 | Backward air knockback |
| 1156 | 3682 | +306.783844 | +9718 | Backward air knockback |
| 1198 | 3684 | −304.883850 | −23622 | Still in freefall |
| 890 | 3731 | −257.783844 | +25094 | Still in freefall |

The largest reading on entry into knockback was +323.660736 after 1140. The following centered poll gave **−16 in all 195 knockbacks**. Across the seven drops, starting the 30 movement sequences on the drop or the following poll yielded no landing at magnitude 306 or higher within 32 updates.

After 1198 and 890 the replay separately tried single B and Z presses on each of the first 12 airborne polls, otherwise centered. Only immediate Z after 1198 landed within 52 polls. It reached floor 1020 at (−308.970, −2633.433, −5437.026) on 3700 with zero speed. None of the 48 aiming trials there walked. After 890 the centered return passed X −4976, Y −4935.342, Z 4754.276 on 3781 while still in freefall.

These are bounded controller comparisons. They leave open different approach positions, later landings and varying the stick over multiple airborne polls. No tested branch reached the monitored T11 wall pair, opened the box or collected the box star.
