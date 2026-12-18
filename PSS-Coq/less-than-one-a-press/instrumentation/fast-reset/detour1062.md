# Shortening the 1062 return

[detour1062.py](detour1062.py) runs the JP controller replays. Supply Kieran's local opening movie with the Wafel Python, using `-B`. Add `--sweep` to regenerate the bounded inherited-A search. The normal window warp follows a prepared castle approach. Only controller inputs vary in PSS. nim identified T11.

## Three replays

The first two follow the [earlier 1136 walk](position1136.md) through 3631. The third varies the walk starting on 3610. A movement here counts one centered update after chute entry. Wall lists count sign reversals and omit incidental pushes.

| Line | Entry sample, speed, yaw | Turns through comparison point | Movements | Sample, speed, yaw |
| --- | --- | --- | ---: | --- |
| Closer | 3635, −353.084, +1114 | 1136 → 1062 → 1211 → 1054 → 1192 → 1034 → 1191 → 1037 → 1189 | 72 | 3707, +281.084, −8228 |
| Shorter | 3637, −350.884, +606 | 1136 → 997 → 1194 → 1030 → 1193 → 1038 → 1190 | 68 | 3705, +282.884, −10678 |
| East | 3635, −353.084, +604 | 1136 → 1009 → 1200 → 1192 → 1037 | 60 | 3695, +293.084, +15022 |

The closer line exits 1189 at (1904.846, −5792.829), narrowing the XZ miss from 18.865 to 10.651 against [prepared row 5057](reset-bypass.md#row-5057). It still lacks 33.697 speed and differs by 6014 yaw units. Centering sends it into 1041. Row 5057 is one successful comparison at +314.781, yaw −14242. Other successful states may require less speed.

For the shorter line, use (13, −54), (8, −50), (−12, −123), (−24, −125), C-up (−50, −123), (0, −120) on samples 3632 through 3637. Two extra walks and four fewer centered updates save two samples and 1.800 speed **to a different wall**. The 1190 exit (1680.183, −6173.415) is 431.296 units from the reference. It turns on 1034 next and heads back to 1194 via 1035. The east line reaches 1037 sooner, then heads toward 1188 and oscillates between 1044 and 1186.

In both inherited-A and A-up JP replays, all three lines agree across histories on position, speed, yaw, action, floor, wall and ordered pushes through the first departure from deceleration or 120 centered movements. None triggers the T11 pair, box, spawned star or pickup in that interval. These finite tests leave controller access to the finish open.

## Bounded JP search

Each group keeps one inherited-A input history per distinct (X, Y, Z, speed, yaw) entry. The script checks turns up to the comparison point for the indicated second wall, stopping other branches after the second turn.

| Branch | Entries | Second wall counts | Continuation |
| --- | ---: | --- | --- |
| Two walks from 3632, then C-up | 4,096 | 1064 × 3,009, 1063 × 1,026, 1062 × 61 | All 61 follow the full nine-turn order through 1189. |
| Three to five walks from 3632, then C-up | 268 | 997 × 155, 1009 × 85, 1063 × 28 | Of 155 turning on 997, 139 turn next on 1184 and 16 take the shorter line through 1190. |
| Vary the initial walk on 3610, then aim around +604 | 1,496 | 1009 × 1,217, 1063 × 176, 1008 × 103 | All 1,217 turning on 1009 continue through 1200 and 1192, then 1,102 take 1037 and 115 take 1042. |

The +604 and +606 examples select different second turns despite just two yaw units between them. The +606 line starts two samples later and with 2.200 less speed magnitude. At 3674 the +604 line receives pushes from both 997 and 1009. The +606 line reaches 997 alone on 3676. This is a useful boundary to retest from an earlier, faster departure. The examples change several variables at once, so the yaw difference alone does not explain the switch.
