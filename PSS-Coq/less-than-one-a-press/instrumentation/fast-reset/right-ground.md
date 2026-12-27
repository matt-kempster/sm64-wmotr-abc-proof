# A grounded right-post exit returns to the road

**Mario can turn west at the right post, pass 894 on the road side and reach floor 1509 without a new A press.** He needs a grounded slide and one last push from 1662. The [JP replays](right_ground.py) work with A held before the PSS window warp and with A up throughout. The castle setup can be prepared. Every input in PSS comes from the controller.

## Why the earlier tap wins

Use the faster column of the [right-post approach](right-inside.md), starting with Kieran’s opening through 461. Replace C-up with B at (10, 64) on the chosen release poll. Keep sliding on the ground. Both routes steer according to the sliding direction, which can differ considerably from the direction Mario faces.

| Checkpoint | Early B | Full charge |
| --- | ---: | ---: |
| B poll | 740 | 2103 |
| Speed on B poll | +101.328354 | +272.731049 |
| Speed on next poll | +99.306076 | +96.641106 |
| Last contact with the side of the post | 745 | 2108 |
| X and Z velocity after that contact | −43.133, −75.869 | −41.573, −67.700 |
| Speed magnitude of that outgoing vector | 87.273 | 79.446 |
| First road-side poll beyond Z −2810 | 759 | 2123 |
| X and Z on 1584 | 1656.092, −2883.132 | 1648.252, −2870.335 |
| Forward speed there | **+99.682404** | **+92.591934** |

On 745 the pushes are 1661, 1667, 1661, 1661, 1662. Mario ends at X 2225 with facing +27177. Watch his X velocity change from +52.638 to −43.133. In `common_slide_action` the slippery wall hit reflects the slide and multiplies its speed by 0.9. That is why the displayed forward speed of +96.970 is higher than the outgoing vector magnitude. On the long charge Mario stays pinned at X 2251, Z −1644 on 2103 despite the +272.731 reading. The stored slide vector has already been limited, so the extra time spent charging buys no improvement on these two runs.

Both then stay on the road without another wall push until past 894. The [turn on 502](carry544.md) still passes the rail faster at +118.478 and keeps airborne steering. The [airborne right-post bound](right-release.md) covers a different action.

## The early line to 1509

Here are the raw sticks after the faster approach through 739. Each row starts at the indicated poll and runs left to right. Tap B on 740 only, with no other extra buttons.

~~~text
740  (10,64)    (−116,39) (−117,35) (−118,31) (−119,26)
745  (−120,22)  (−107,60) (−101,71) (−93,81)  (−85,89)
750  (−78,96)   (−71,101) (−64,105) (−58,109) (−52,111)
755  (−47,113)  (−42,115) (−38,117) (−34,118) (−30,118)
760  (−29,119)  (−24,120) (−19,120) (−13,121) (−9,121)
765  (−10,121)  (−12,121) (−13,121) (−13,121) (−15,121)
770  (−24,120)  (−34,118) (−35,117) (−30,118) (−18,120)
775  (−18,120)  (−18,120) (−19,120) (−19,120) (−18,120)
780  (−13,121)  (−18,120) (−11,121) (−7,121)  (0,121)
785  (0,121)    (8,121)   (10,121)  (10,121)
~~~

After the crossing, the first rail push is 1050 on 764. The subsequent walls include 1048, 1049, 1044, 1045, 1041 and 1042. These are pushes and need not each cause a reflection. On 788 Mario reaches (1221.499146, −2347.378418, −5667.039063), **0.026255 horizontal units** from the [1509 reference](front1191.md). His speed is +101.621712, yaw −29674 and XZ velocity (−29.731, −97.175). The prepared finish used +316.587463 in deceleration with a supplied yaw. Nothing here shows that the same speed is needed for a slide. The 160 action and stick tests per history on 789 all kept Mario in grounded butt slide for the next 15 updates. There was no T11 pair or box-star event.

For the full charge, keep the faster approach through 2102, then use these inputs with B on 2103 only.

~~~text
2103  (10,64)    (−102,−70) (−99,−73) (−97,−77) (−94,−80)
2108  (−92,−83)  (−108,59)  (−102,70) (−94,80)  (−87,88)
2113  (−80,94)   (−73,99)   (−67,104) (−60,107) (−54,110)
2118  (−49,113)  (−44,115)  (−39,116) (−35,117) (−31,118)
2123  (−26,119)
~~~

## Search scope

* `search` tests five B sticks on each of 15 polls. For grounded outcomes it tries 64 relative steering directions with inherited A. Of 4,352 follow-ups, 1,090 showed negative X velocity while still grounded within 25 updates. The screen checks the velocity sign, not completion of the route.
* `road` uses five updates of steering relative to slide yaw, +13312 after 740 and +22528 after 2103. Of 129 onward steering choices with inherited A, 92 and 87 respectively passed the road-side checkpoint. The winners used −768 and −1024 relative to slide yaw.
* `after` compares 65 directions per crossing for up to 45 more updates. 28 early continuations and 30 late ones reached 1509. None saw 1040, airborne butt slide or the T11 pair in that grid. It repeats the winners with A up.
* `refine` tries 851 schedules including the original for the 29 updates after 759. It replays the winning raw inputs in both histories and checks the 160 continuations from the close pass.
* `menu` tests 30 standard action sequences beginning on every poll from B through 36 polls after each crossing, following slide yaw after the crossing. Each test watches ten updates. Among 3,390 trials per A history no arrival above +118 on 1584 beyond Z −2810, T11 pair or box-star event was recorded. These checks are finite JP comparisons.

From the workspace with the [guide variables](../../docs/guide.md), run one mode per invocation.

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/right_ground.py" build/pss-tyler/into1044/fast44.m64 refine
~~~
