# The side of the right post can turn Mario west

**Mario can take the turn and clear Rory Coughlan’s rail with steering left. This line turns before charging. A [different line](right-ground.md) gets back onto the road after charging.** The same inputs work with inherited A and A up throughout in JP. Both histories start at the normal window warp after castle setup with Kieran’s opening. No in-course setup or new A press is used.

## Turn before the front catches Mario

Use the [faster right-post walk](right-inside.md) through poll 525. Keep the chosen A history. Press B only on 526 and use the following sticks in order.

~~~text
526  (94,81)    (87,88)   (82,92)    (82,92)   (82,93)
531  (72,100)   (46,114)  (34,118)   (−118,−32) (−121,11)
536  (−115,42)  (−107,62) (−106,62)  (−101,70) (−95,79)
541  (−89,86)   (−83,92)  (−75,98)   (−68,103) (−61,107)
546  (−57,109)  (−54,111) (−51,112)  (36,117)  (31,118)
551  (28,119)
~~~

On 533 Mario touches 1661 and 1662 on the inner side without touching the front at 1667. He reaches X 2225, Z −1698.238 on floor 1541. **Facing still reads +25016 while velocity has already turned west and downhill** to (−50.828, −55.394) in X and Z. The speed display says +83.533. The new velocity has length 75.180. On a slippery wall hit, `common_slide_action` in `src/game/mario_actions_moving.c` reflects the slide direction and keeps 90% of the stored slide vector’s length. It leaves facing to catch up later. A search requiring Mario to face west on the contact update would discard this line.

On 548 Mario leaves the road in airborne butt slide at +86.471. Three polls later he crosses Z −2810 above 1584 at **+86.920578**, with one push from 1050 and none from 894. This is 31.558 slower than the [direct +118.478394 bypass](carry544.md). Every one of 165 steering continuations per A history bounced. Of those, 101 passed over floor 1508 or 1509. None triggered nim’s T11 pair or the box star.

## A second takeoff over 1509

Follow that same sequence through 551. Use these sticks with no extra buttons.

~~~text
552  (−91,83) (−98,75)  (−101,71) (−102,69) (−10,121)
557  (−15,121) (−16,121) (−13,121) (−13,121) (7,121)
562  (−7,121)  (9,121)   (0,121)   (7,121)   (0,121)
567  (0,121)   (0,121)   (0,121)   (7,121)   (−7,121)
572  (−7,121)  (−7,121)  (−10,121) (0,121)   (0,121)
577  (0,121)   (−10,121) (−12,121) (−13,121) (−51,112)
582  (−61,107) (−62,106)
~~~

Mario rebounds on 1584 at 555 and lands on 895 at 563. He slides across 1040 on 578 at +101.533 and leaves the ground again on 579. On 583 he flies over 1509 within **0.091 horizontal units** of the [reference](air1509.md) at (1221.508911, −2195.958008, −5666.936035). He is still 151.285 units above the road at +101.652344 and yaw −30814. This is an airborne approach, well short of the +316.587463 in the grounded comparison that needed a supplied turn.

Aim a quarter turn to the positive side of facing for six more polls, then along facing. The turn buys 3072 yaw units by 589. He lands on 1500 on 590 at +93.707, facing −27742. Neither replay triggers the T11 pair, box or star through 610.

## A faster grounded crossing

Follow fast44 through 461. Use (8, 127) on 462–479 and (0, 127) on 480–501, with B only on 480. Then use these sticks with Z only on 502.

~~~text
502  (112,50)  (113,47)  (114,44)   (115,42)  (116,40)
507  (116,38)  (117,36)  (117,35)   (117,36)  (117,36)
512  (117,37)  (117,37)  (116,38)   (117,37)  (−85,89)
517  (−76,97)  (−68,103) (−59,108)  (−52,112) (−44,114)
522  (−38,117) (−32,118) (−26,119)  (−21,120) (−17,120)
527  (−13,121) (−10,121) (−7,121)
~~~

The crouch slide turns into a butt slide on the descent. The single hit on 1661 on 515 leaves velocity (−46.267, −76.393). Mario passes 894 on the road side without a push from it on 529 at +100.891769. This line stays grounded at the crossing. Its higher speed does not establish the airborne continuation above.

## Reproduce

Use the [workspace variables](../../docs/guide.md) and the [JP replay](right_entry.py). The search screens favor inherited A. The recorded winners above were replayed with the same raw inputs and A up throughout.

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/right_entry.py" build/pss-tyler/into1044/fast44.m64 winner
~~~

* `winner` plays the complete airborne approach through 610 from both A histories without branching. `target` reproduces the 1,201 steering schedules tested from 551 toward the airborne pass on 583.

* `baseline` tries the 30 movement sequences plus 65 B sticks before the first hold on each of 528–534 for both rightward walks. The side turn appears on both.
* `edge` tries a B tap on 514–534 with 33 aiming offsets on both walks. Of 582 contacts, 207 immediately had negative X and Z velocity. The 13 follow-ups per such contact aim relative to slide direction. Of 2,691 trials, 1,266 reached the road over 1584 without 894 in the follow-up. `replay` checks the +84.663 airborne and +89.839 grounded examples from this screen.
* `tune` varies sticks starting at 526 for 1,801 schedules, including repeats. It found 577 airborne crossings over 1584. From the fastest, 33 turns for five durations gave the 165 continuations each, watching up to 56 polls.
* `roll` varies the approach before 502 and tests Z on 502 or later B after starting a turnaround. Of 8,388 starts, 566 touched the post and 23 turned west and downhill on first contact. There were 156 successful grounded crossings in the follow-ups. `crouch` replays the fastest crossing and tries 1,350 more schedules from that hit, yielding 582 grounded and one airborne crossing at +75.013.

These are sampled opportunities before charging. They do not transfer the [stored +272 speed](right-release.md) to the side turn.
