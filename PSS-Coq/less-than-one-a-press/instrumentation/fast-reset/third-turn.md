# Can 894 or 1690 turn Mario downhill after 1188?

**Both contacts are playable after extra turns. Neither produced the downhill reflection.** The fast direct line misses both walls. The detours that reach them last turn on 890. One puts Mario almost exactly in Rory Coughlan’s corner, but he is decelerating and falls off a moment later.

These are JP Wafel controller replays using Kieran’s opening through the normal PSS window and the floor 982 charge. The game setup is outside PSS. Checkpoints restore the whole run before trying a different input. No position, speed, action or heading is supplied in these replays. The results below matched with inherited A (0.5×) and A up throughout (0×), with no new press. This branch aims at [Rory’s pin](../../docs/rory-pin.md) or a landing that skips the charge there. It is separate from nim’s T11. Neither has a continuous box-star pickup from entry here.

## Watch the update after contact

| Controller replay | First wall contact of interest | What happens |
| --- | --- | --- |
| 10/3070 through 1193 → 1188 → 1049 → 890 | 1690 twice on 3739, signed speed −249.784 | Freefall, still moving uphill at +208.324 along Z. |
| 1164 through 1188 and eventually 1050 → 890 | 894 and 1050 on 3736, +243.107 | Still on 1541. Another 894 push on 3737, then freefall at +242.107. |
| 1783, repeated 890 and 1050 turns | 894 and 1050 on 3749, +239.884 | Drops on 3750. A B dive on 3751 can go downhill, at a steep cost. |
| 281 and 1998 | 894 on 3717 and 3736 respectively | Both drop immediately. The second gets to X 1455.902, only 0.098 west of the road. |

West means decreasing X. Downhill here means decreasing Z. A negative speed means Mario is traveling backward relative to his facing. It tells us little about downhill travel on its own.

**Why two pushes can give zero turns.** In the game's `perform_ground_quarter_step` (src/game/mario_step.c), each quarter first tests a radius of 24 at height +30 and then 50 at +60. A wall can move Mario during either test. The game checks the floor before it returns an ordinary wall hit. Here the next floor is 1653 at the bottom of the void. Mario leaves the ground instead. On supported ground a glancing upper contact can also leave facing alone. The game ignores ordinary turns for absolute facing differences from 0x2AAA through 0x5555 relative to the wall normal. An earlier push need not be the wall result returned at the end of the movement. In `act_decelerating` (src/game/mario_actions_moving.c) the first-person request restricts action changes. Leaving the ground takes Mario to freefall. The usual very slippery wall response would reverse the speed sign and change his facing.

### 1690 is reachable on the long way round

Use the fast44 inputs through 3622. Over the next four samples use (−40, −125), (−83, −118), (−103, −121) and (−121, −118). Use C-up with (−75, −92) on 3627, then (0, −120) without C-up, then center. [All eight input sequences](third_late.py) turn at 1193 on 3715, 1188 on 3722, 1049 on 3727 and 890 on 3733.

On 3739 the third quarter moves Z from −1733.647 to −1743 to −1769. Both pushes come from 1690. Mario is at X 1428.536, already 27.464 units west of the road. In 10/3070 he keeps facing +26683 with velocity (−137.815, +208.324) in X and Z. The 1,440 changes around the four turns and drop per A history all preserve the measured motion. The 1,560 air continuations per history use 65 stick choices with B, Z or neither on 3740 and run through 3763. None brings Mario closer horizontally to (1480, −2786.16) than at the drop. Centered B dives into 1700, neutral brushes 1699 and Z stops horizontal motion.

### 894 can put Mario at the corner for one update

Use the [short template](drop_checks.py) through 3625, replacing 3604 with (60, −54) and 3625 with (−46, −81). Use C-up with (−73, −123) on 3626, then (0, −120), then center. On 3736 the pushes are 1050 six times, 894 once and 1050 again. Mario is at (1479.934692, −1942.605347, −2786.186279), about 0.0704 horizontally from the rounded reference above. He still faces −13721 with +61.238 along Z. On 3737 he goes over the edge. A freeze-frame hides the difference between reaching the corner and holding the pin.

For 1783 use fast44 through 3625 with (−17, −37) on 3622 and (−48, −60) on 3625, then C-up with (−77, −128), then (0, −120), then center. On 3751 tap B with (67, −100) and keep that stick. Mario has velocity (−47.464, −5.642), but four pushes on 893 keep Z at −2760. Only on 3752 does he actually move both west and downhill, to (1327.157, −2764.338) in X and Z.

[Four controller checks](third_end.py) cover 540 ground variations per A history with unchanged motion, then 780 air continuations per history over 24 updates with the same 65-stick and three-button-choice test. Only dives achieved both negative components. Their peak horizontal speed with both components negative was about 49.745. No box hit or pickup occurred in those continuations.

## Why the direct route misses

From the [earlier +304.364 line](west1193_rory.md), Mario leaves 1188 at sample 3676 with +314.363586 and facing −4196. His movement uses the −4208 table heading. In the calculator, the first upper query on 3686 is at (1476.111084, −2784.168945) in X and Z, 20.111 too far east for 894. At the next quarter X is 1446.386719 but Z is −2714.532715, already 45.467 beyond the outer limit of −2760. The JP replay drops there with +304.363586.

* [Ground search](third_turn.cpp). The inherited-A survey includes 133,342 archived starts and 1,248,369 modeled last walks, including repeats. Follow supported ground movement through 3795 while pre-update speed magnitude is at least 240. Of 1,381,711 starts, 183,781 turn on 1188 at least once. From each of 188,049 visits check up to 32 more updates, stopping for a new turn, drop or unsupported movement. There are zero direct pushes by 894 or 1690. Of 44,741 visits with 1193 as the previous turn, 44,733 drop and eight turn on 1049. Among 65,083 upper queries in the expanded 894 Z band, the smallest X is 1476.108276. In the wall's X range the least Z is −2755.852295. Separately, both 161-row earlier input sets have 96 paired visits each, all drops.
* Allowing later turns in the main survey gives 2,592 runs touching 894 (2,548 immediate drops, 44 still grounded that update) and eight touching 1690 (all drop). In all cases the last turn before first contact is 890. Neither target wall produces a turn. Only the selected runs above were replayed with both A histories.
* [Adjusting the approach](third_aim.cpp). For each of two via1136 variants, combine 67 × 66 controller choices on 3602–03, then try 7,784 stick headings on 3611, keeping one per distinct steering change. The model checks 1,641,938 and 1,646,355 supported walks respectively. It stops after 3749, at magnitude 240 or below, on unsupported movement or at a different 1188 facing than −4196. Zero 894 hits. [Replaying ten distinct drop Z values per variant](third_aim.py) with both A histories confirms the misses. These are counts of tests, with repeats.
* The closest of those 20 checks on Z uses (111, 46), (46, −111), (8, 0), (−34, −128) on 3602–05, then C-up (−7, 8) on 3611, otherwise the first via1136 line in [the replay list](rory_approach.py). Via 1008 it drops on 3691 at +279.242950, X 1451.174438, Z −2745.498291. That is 14.502 beyond −2760. Keeping 1009 instead with (23, 118), (46, 111) on 3602–03 and C-up (−33, −122) on 3611 gives +282.127808 and Z −2745.450684. A faster line through 1008 gives +297.977722 at Z −2741.822754.
* [Movement changes](third_air.py). Two direct replays give 690 comparisons on the ground per A history, all unchanged. After the drop, 2,080 branches per history use 65 sticks with B, Z and C-up combinations or delayed B or Z. Across 32 updates only 1051 and 1052 push Mario. Another 8,450 two-stick trials per history change sticks after two updates. None touches either target in the four updates crossing the post.

## What Rocq rules out

[RoryThird.checked](../../proofs/RoryThird.v) is part of [the PSS boundary](../../proofs/MainTheorem.v). The audit passed with 64 modules and the six permitted foundations. These statements use JP and US static triangles and direction tables. They rely on the indicated geometric and movement assumptions.

1. For the ordinary 1193 → 1188 turns, use incoming facing 16384…32767 with positive speed or −16384…−1 with negative speed, with no extra change in between. Outgoing facing lies in −5211…−3256 or 27558…29513 respectively. The signed table directions give effective travel headings −5216…−3264. All go west and uphill.
2. For 894 take a quarter with projected scale from 58 to 100, starting X at least 1455. Allow up to 0.5 extra westward travel and ±0.5 error in Z, including earlier corrections. To put the upper query in the wall’s horizontal span and Z band [−2860.01, −2759.99], the previous point must have X below 1505 and −2961 < Z < −2810, within 49.5 X units of the plane of 1050. The 65,083 queries above all meet the movement bounds and fall outside that necessary starting region.
3. For 1690 the wider ordinary west/uphill departure directions from 1188 lose at least 0.32 X per unit of uphill Z. Sum nonnegative travel in those directions. Starting at X ≤ 2252 and Z ≤ −4812, an upper bound of 125 on extra X + 0.32 × extra Z excludes the post at Z ≥ −1770. Starting at X ≤ 1607 and Z ≤ −2659, the corresponding allowance is 80. Rounding and unmodeled pushes go in that allowance. A turn on 1049 can break the direction assumption.
4. Across 1,126 static triangles per edition, a projected upward floor above −8191 at positive X and −2810 < Z < −1719 needs X ≥ 1456. Both target walls end at X 1456. If a push changes only Z and the floor uses the truncated positive X, only X exactly 1456 can satisfy both requirements in that strip. Even there, Mario can still drop. The mixed pushes at 894 and 1050 can change X.

**A supplied countercheck.** In [the calculator](third_border.cjs), start at (1573.1923828125, −1867.07568359375, −2029.5517578125), +301, facing −4196. This pose is supplied from the start. On quarter four, 1690 turns Mario at X 1456, Z −1769 on 1220 with −300 and facing +4196. He drops on the next quarter. Reduce starting X by 1/8192 and he touches the wall but immediately drops. Increase it by the same amount and he misses. At the exact edge all 23,472 supplied follow-ups (1,956 headings per sign, two signs, magnitudes 240, 288, 300, 315, 350 and 400) drop on quarter one. This finite experiment leaves controller access and other follow-ups open.

**Where to look next.** Change the turn before 890 to reduce westward drift and keep more speed. Score the action and both velocity components one update after 894. Preserve mixed 1050 contacts in the search. They can return Mario to the road where a lone push would fail.

## Reproduce

Use the local input banks described in [the original survey](rory_approach.md). From the workspace root in PowerShell run the JP checks and prepare the optional search tables.

```powershell
$src = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = 'build/pss-tyler/into1044/fast44.m64'
foreach ($test in 'third_air','third_aim','third_late','third_end') {
    & $py -B "$src/$test.py" $movie
    if ($LASTEXITCODE) { throw $test }
}
node "$src/third_border.cjs"
New-Item -Force -ItemType Directory build/pss-tyler/third-search
& $py -B "$src/third_aim.py" $movie build/pss-tyler/third-search/fast.in --seeds
& $py -B "$src/third_aim.py" $movie build/pss-tyler/third-search/slow.in --seeds --slow
```

For the larger surveys run from the workspace root in Ubuntu-24.04.

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/third-search
for name in third_turn third_aim; do
  g++ -O3 -std=c++17 -fopenmp -ffp-contract=off -Ireference-sm64-decomp/include "$src/$name.cpp" -o "$out/$name"
done
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=3
../third-search/third_turn 2> ../third-search/contacts
for name in fast slow; do
  ../third-search/third_aim "../third-search/$name.in" > "../third-search/$name.out"
done
```

The last two files report the three raw stick pairs, Z, X, signed speed, sample, 894 push flag and last turn. Sort on column seven numerically and take ten distinct Z values in each to compare with the saved controller cases.
