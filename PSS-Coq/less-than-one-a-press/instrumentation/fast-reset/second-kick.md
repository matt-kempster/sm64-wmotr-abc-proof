# Redirecting the second jump kick

**Wall 698 can be cleared. Landing on the slope then costs most of the speed.** A second approach uses the east wall instead and preserves the next walking turn. None of the new replays reaches nim’s T11 or collects the box star.

These are JP Wafel controller tests after the normal window warp from a prepared castle approach. Kieran developed the reference recordings. All new in-level continuations use pads only. Samples denote completed updates. The main history inherits A from before the warp and never releases it. The A-up comparison starts with A up and can diverge before the first kick. No A press is added. Speeds below are signed forward speeds. Travel is measured in XZ after all pushes.

## Change just one stick

Follow the [flat-lip line](lip-timing.md) through 3637. Walk without a new button on 3638, then press B with (−120, 0) on 3639. Center the stick after that.

| Stick on 3638 | Facing | Floor after walk | Speed on 3639 | Travel on 3639 | Pushes on 3639 |
| --- | ---: | ---: | ---: | ---: | --- |
| (14, −18) | +950 | 1790 | −354.155243 | 40.488 | 698 repeatedly |
| (13, −18) | +324 | 1790 | −354.109711 | 19.551 | 698 repeatedly |
| **(12, −18)** | **−345** | **1785** | **−354.218842** | **359.969** | **779 twice** |

On the last line 698 still pushes during the walk. The walk ends against 773 at X −6880.803, Z 4238.393. The kick carries Mario to X −6817.141, Z 3884.098 over 778. Every neighbor within one raw unit of the original stick on each axis still hits 698 on the kick. With A up, all ten comparisons give moving punch then walking.

The earlier [29.596 displacement](../../docs/wall-orders.md#results-from-the-controller-searches) was on **3654 during the third kick**. The comparison above holds time fixed at **3639 during the second kick**.

### Every initial stick with the same B input

[second-kick.py](second-kick.py) branches from one full state and checks the action execution log as well as the final action. The 195 immediate landings execute the kick on the same update.

| Floor after 3638 | Action at the end of 3639 | Floor queried | 698 pushed on 3639 | Raw sticks |
| ---: | --- | ---: | --- | ---: |
| 778 | Butt slide without kick | 778 | No | 33,220 |
| 1790 | Jump kick | 1790 | Yes | 31,764 |
| 1790 | Jump kick after neutral input | 1790 | No | 225 |
| 1783 | Freefall landing | 778 | No | 195 |
| 1785 | Jump kick | 778 | No | **110** |
| 1790 | Jump kick | 778 | Yes | 22 |

The 110 clean airborne crossings use eight walking facings. On (12, −18), the landing on 3640 retains −351.868835. The first butt slide update keeps −343.899475, the next only −97.068031. In `src/game/mario_actions_moving.c`, `common_landing_cancels` tests `should_begin_sliding` before the first-person and timer exits. A negative speed on this slide does not save the walk. The [earlier landing study](lip-timing.md#why-one-sample-matters) explains why the flat alternative works.

### Change the first landing instead

[kick-prefix.py](kick-prefix.py) keeps the original line through 3633, uses (X, 110) on 3634, centers through 3637 and presses B + C-up with (−57, 96) one update earlier on 3638. Of the 256 X values, −42 through +54 all cross into 778 in jump kick above 350 magnitude. **+20 through +54 skip 698 on that kick.** At +19 the sequence of pushes is 698 → 773 → 779 → 779. At +20 it is 779 → 779 and the speed is −355.881683.

On that +20 line use (−47, 101) on 3639. All 65,536 raw sticks without other new buttons on 3640 start a butt slide on 778. They give 103 facings and speeds from −354.085266 to −339.921875. Center on 3641 and the largest remaining magnitude is 97.079109. This only covers that landing and that last centered update.

## Keep the next walk

**West side.** Use 698 to hold Z at 4168 during the second kick. Aim against the facing while airborne to reduce the backward speed loss. Center on 3650–3652, aim a walk with C-up on 3653 and use (0, −120) on 3654. The fast example walks onto 1783, then travels **349.337** units in deceleration on 778 at −344.268280 and yaw −1828. This is the same sample where the original third kick travels 29.596.

The search tries one stick each for 19 available facings from 0 through +140 on 3638, B on 3639 and five final air steering offsets on 3649. All 95 runs land. Of those, 91 end the centered updates at Z 4168 with X from −7030 through −6920. From each, try one stick per predicted negative walking facing. Of 19,907 trials, retain 2,082 distinct (X, Z, speed, facing) entries on 778 in first-person deceleration with the walking facing intact. They span 774 facings from −1994 through −39 with gaps.

**Original walking stick.** [kick-air.py](kick-air.py) keeps (14, −18) followed by B at (−120, 0). A 17 × 17 constant-stick grid in the air lands on 1790 at yaw +950 in all 289 cases. A separate varying-stick line uses (−36, 108) on 3640–3648, (−23, 107) on 3649, three centered polls, three (−120, 0) walks, C-up with (−54, −126) on 3656 and (0, −120) on 3657. It leaves at −340.154114 and yaw −7150. After 1001 → 1195 → 1014 → 1202 → 1191 it reaches yaw −32078 at −262.154114 on 3735. It misses the pair before freefall on 3792.

**East side.** From [fast44](../air-1044/starts.py) through 3606 take the `1189` pads in [kick-prefix.py](kick-prefix.py). Kick on 3608 by 735, walk across the room, kick on 3640 by **696**, land on flat 1787 on 3650 and center three updates. Use C-up at (−44, −122) on 3654 to walk onto 1783 at −344.157471 and yaw +1097. Use (0, −120) on 3655 to enter 782 at **−343.157471**. Mario avoids 698 throughout this continuation. Omitting only B on 3640 sends him to the rear wall at speed zero by 3655. With A up both kicks become moving punches and he is still on 1787 at −110.183868 on 3655.

The turns are 1136 → 1063 → 1211 → 1054 → 1192 → 1034 → 1191 → 1037 → 1189. Contact with 1034 alone does not give the T11 overlap. A shorter variant via 1136 → 1009 → 1200 → 1192 → 1037 gives +282.156708 at yaw +15271 on 3716. It pushes on 1038 and 1037 without touching 903.

Varying every C-up walking stick on 3654 separately for the two east starts yields 365 and 154 inputs preserving the chosen facing on 782 after the fixed 3655 pad. These give 47 and 21 distinct entries by the same four coordinates. The 68 facings range from +355 through +1451 with gaps.

## Where the speed goes

For each entry, replay **one actual controller history** and center for up to 120 updates or until leaving deceleration. Other histories with the same four observed values may differ. No complete state equivalence is assumed. [second-kick.cjs](second-kick.cjs) also uses the calculator’s static ground model to the first unsupported step. JP and model agree on the aggregate turn counts and fastest positive exits below. These counts refer to starting entries, with repeat turns counted once per column.

| Side | Entries | Turn on 1189/1190 | Positive exit | Positive in −14592…−13984 | Fastest positive exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| West | 2,082 | 904 | 848 | 215 | +280.268280 |
| East | 68 | 13 | 13 | 0 | +268.157471 |

No JP tail logged 903 or the T11 pair. The model also found no pair. The reference for distance is the [prepared row 5057 exit](reset-bypass.md#row-5057) at (1899.430420, −5802.002930), **+314.780701, yaw −14242**. Its speed is one working example. The global minimum is open.

| West example | Sample | Wall | X, Z | Speed | Facing |
| --- | ---: | ---: | --- | ---: | ---: |
| Fastest positive | 3718 | 1190 | 1745.873, −6062.134 | +280.268280 | −6958 |
| Closest XZ | 3726 | 1189 | 1898.652, −5803.321 | +272.261047 | −10708 |
| Closest XZ within the sector | 3732 | 1190 | 1777.741, −6008.147 | +266.261017 | −13988 |

The fastest line takes 64 movements from the chute through 1139 → 1061 → 1209 → 1055 → 1014 → 1200 → 1190. It already has only −306.268280 leaving 1055. The closest line adds 1042 → 1189 and misses by 1.530358 units, 42.519654 speed and 3,534 yaw units (19.41°). The closest in-sector exit remains 239.382187 units away. The earlier [single-kick west line](lip-walk.md) is still faster on its similar return.

## Does the east side need a second kick?

**Changing the walk can save ten updates and 4.965 speed at the chute.** The east comparison above omits only B and stops. [kick-walk.py](kick-walk.py) also changes the approach. Keep the east first kick and walk through 3638, then take the following raw sticks.

| Sample | 3639 | 3640 | 3641 | 3642 | 3643 | 3644 | 3645 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Stick | (79, −116) | (23, −27) | (35, −55) | (31, −89) | (13, −61) | (−19, −127) | (0, −120) |
| Extra button | — | — | — | — | — | C-up | — |

This gives **−348.122711 at yaw +882** on 3645, avoids 698 and reaches 1189 at +275.122711, yaw −7996 on 3718. The order is 1136 → 1063 → 1211 → 1054 → 1192 → 1038 → 1191 → 1037 → 1189. The A-up control is stationary by 3718.

Change just 3643 and 3644 to (16, −75) then C-up with (−21, −123). At yaw +671, the shorter 1136 → 1009 → 1200 → 1192 line arrives on 1192 at −291.122711 and yaw +32373 on 3702. The next turn on 1037 four updates later leaves +287.122711 facing +14955, traveling east away from T11.

The walk search samples two or three additional walking sticks after 3640, then one C-up stick per predicted positive facing through +2800, followed by (0, −120). It retains 1,218 different (sample, position, yaw) starts on 3644 and 1,147 on 3645. Of the 2,365 representative continuations with the same neutral stopping rule, 291 give a positive turn at 1189/1190. None of those turns has a facing in the target sector. None of the replays touches 903 in the test window.

## A target for a shorter route

The [1009 shortcut](../../docs/wall-orders.md#which-orders-fail) needs yaw +1096 through +1160 before 1135 or 1136 to produce the desired next direction in this turn order. Compare the first two **turns**, ignoring pushes that do not reverse the sign of speed.

| East-side route | Starts in that yaw range | First two turns for those starts | Starts turning directly from 1135/1136 to 1008/1009 | Yaws of those direct starts |
| --- | ---: | --- | ---: | ---: |
| Second kick | 7 | 1136 → 1063 | 21 | +355…+527 |
| Walk | 64 | 1136 → 1064 | 72 | +531…+671 |

The ranges only give extrema. The +671 walk reaches the desired wall order but its initial facing is still 425 units (2.33°) below the lower edge. The +1097 kick gets the desired facing but hits 1063 next. The most useful next test is to change the approach **before** the final C-up walk, shifting X and Z at 1136 while keeping the +1096…+1160 facing into it. Check the 1063/1064 clearance and the remaining speed on 1009 together. Reaching that order alone would still leave the later T11 turn unresolved.

## Reproduce

Open the [controller calculator](../../docs/wall-orders.md#searching-controller-inputs) and select the editable studies. Use **Redirect the second kick** to compare raw X 12, 13 and 14. **Land flat and leave for 1190** and **Approach the working 1189 exit** use the two west lines. **Avoid 698 on the east side** compares B + C-up against C-up alone. **Walk along 696 instead of kicking** shows the faster comparison.

For the full searches, use the project Wafel Python with `-B` and the local JP opening movie as the first argument to each script. Paths below are relative to the workspace.

- Run `second-kick.py` without extra options for the direct comparisons. Add `--sweep` for every initial stick.
- Run it with `--approaches build/pss-tyler/second-kick/approaches.json --tails build/pss-tyler/second-kick/approaches.json` for the west entries and JP returns. Repeat with `--east build/pss-tyler/second-kick/east.json --tails build/pss-tyler/second-kick/east.json` for the east side.
- With both files and the generated calculator in place, run Node on `second-kick.cjs` for the static comparison.
- Use `kick-prefix.py --sweep` (movie before the option) for the earlier change and east routes, `kick-air.py --survey` for the original +950 turn and `kick-walk.py` for the walking alternative.

These are bounded tests. They do not exclude other controls, earlier departures, different actions or cheaper T11 finishes. No global speed bound or new Rocq theorem follows.
