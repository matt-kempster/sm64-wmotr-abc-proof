# Positioning with the last airborne stick

**A controller can change the landing position while retaining identical signed speed and facing.** This works for three unobstructed updates after the floor 982 charge. It also works along the west wall before the chute, where the resulting position can determine whether Mario gets another fast walk or a speed-losing slide.

All JP replays use the ordinary PSS window warp from a prepared castle approach. No in-stage state is supplied. Each comparison fixes A before entry and keeps it held or up. The sample numbers follow Kieran’s recording. nim identified T11.

## Three unobstructed updates from 1788 to 1795

Follow the [alternate landing replay](../instrumentation/fast-reset/alternate_landing.py) from the charge through sample 3602. Choose one of the two sticks below on 3603. Then use (7, 0) for 3604–3606. Both histories give the following results.

| Air stick on 3603 | X on 3603 | X velocity | X on 3606 | Z on 3606 | Speed | Facing |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (+126, −70) | −5890.407 | +10 | −5860.407 | 6466.899 | −371.039551 | −32768 |
| (−128, +71) | −5905.407 | −10 | −5935.407 | 6466.899 | −371.039551 | −32768 |

The touchdown accounts for 15 of the **75 units of X separation**. Each of the next three updates adds another 20. Both travel 1113.117 along Z in those three updates. No wall pushes occur. Replacing (7, 0) with (8, 0) removes sideways speed and leaves −349.219482 on 3606. The neutral branch retains 21.820 more speed magnitude.

Apply the same C-up walk (11, −47) on 3607, (0, −120) on 3608 and center afterward. The gap initially grows, then shrinks as the two paths hit the same walls.

| Sample | Event | XZ separation |
| ---: | --- | ---: |
| 3608 | Depart 735 at −368.939545, yaw 0 | 90.887 |
| 3614 | Enter 782 | 34.878 |
| 3638 | Reflect on 1135 | 6.731 |
| 3673 | Reach 1188 at +303.939545, yaw −4196 | 0.229 |

Neither run reaches the T11 pair through 3680. The 30 alternatives on 3607 for each position and A history include eight jump kicks per inherited-A position and eight moving punches per A-up position. To use the separation, change the departure before the reflections bring the routes together.

### A controller choice between 1007 and 1008

Change the C-up stick on 3607 to (+127, 0) for **both** paths. Keep the rest identical. The 75-unit X gap survives that walk. Mario has exactly the same signed speed and facing on both paths on every sample through 3652. The position difference sends one line through 778 and the other through 782. They turn on 1135 at +338.939545, yaw +15514, on 3638. They then take different routes.

| Last air stick on 3603 | Next turn | Speed and yaw after that turn | Sign-changing walls through 1188 |
| --- | --- | --- | --- |
| (+126, −70) | 1007 on 3654 | −322.939545, +9468 | 1135 → 1007 → 1204 → 1019 → 1200 → 1018 → 1199 → 1188 |
| (−128, +71) | 1008 on 3653 | −323.939545, +1532 | 1135 → 1008 → 1200 → 1194 → 1188 |

The first line receives pushes from 1008 before the 1007 turn. Counting every push as a reflection would miss the distinction. Both A histories reproduce the split. Neither gets the pair or the box through the earlier of leaving deceleration and sample 3684. The [joint air and C-up search](joint-landing.md) improved the 1135 departure by 1.5 and reached a usable 1189 position on an adjusted approach. The necessary speed and yaw for that finish remain unresolved.

## A smaller change at the chute decides the action

Follow the [west-side CSV](../instrumentation/fast-reset/lip-1189.csv) through 3633 with inherited A. Change only the stick on 3634, the last kick update. Keep the three neutral polls, C-up with (83, −64) on 3638 and (0, −120) on 3639. The [position replay](../instrumentation/fast-reset/neutral_position.py) compares the following cases.

| Stick on 3634 | X on 3637 | Z on 3637 | Speed on 3637 | Outcome |
| --- | ---: | ---: | ---: | --- |
| (−127, +101) | −6987.428 | 4168 | −356.810089 | Walk on 1783, decelerate on 778 at −354.710 and yaw −1669 |
| (−89, +123) | −6975.990 | 4168 | −356.810089 | Walk directly onto 778, slide down to −97.088 by 3640 |
| (−128, −125) | −7022.115 | 4168 | −355.307251 | Wall resets facing to −32768 on 3639 |
| (+62, +58) | −6876.862 | 4233.675 | −355.307251 | Wall 773 pushes Mario to 1785, then 778 gives a fast grounded slide |

All four still face −1058 on 3637. In each pair the signed speed matches exactly. The first pair is **11.4375 apart**. The second differs by 145.253 in X and 65.675 in Z after an extra wall correction. The last air stick changes horizontal velocity and can change the camera heading too. Identical later raw inputs need not give identical intended yaws. A up produces a moving punch earlier, so this landing comparison requires inherited A.

The first row gets to 1189 on 3707 at +286.710083, yaw −10559, X 1873.3335, Z −5846.2114. The [older line](../instrumentation/fast-reset/lip-walk.md) remains a closer position match. The fourth row provides the [complete stick check on 3639](air-butt-access.md#trying-the-same-action-at-300-or-more).

### How many directions open up?

The inherited-A screen combines 74 last-air controls with a sample of the C-up walks on 3638. It tries every sixth distinct predicted facing in sorted order, also retaining −1725, −1637 and −626 when present. It requires the walk on 1783 without sidestepping followed by deceleration across Z 4067 with facing retained. **460 distinct chute headings** worked between −3106 and −99, with gaps. These counts describe this sample only.

For each heading, follow the fastest retained example in centered deceleration through at most 3729, stopping on an action change or below 265 magnitude. There were 43 sign-changing turns on 1189. The fastest was +289.722229 on 3704, facing −4205, with (−76, +90) on 3634 and C-up (41, −29) on 3638. It went through 1135 → 1208 → 1000 → 1156 → 1002 → 1198 → 1189. The exact position match at +286.725433 and −10503 from the original CSV also appeared. Neither meets the [prepared pickup](../instrumentation/fast-reset/lip-walk.md) at +312.692230 and −14033. Those values describe one known success, not a universal minimum.

A separate comparison from the first row tries the 30 movement alternatives at 3623–3624 and 3633–3639, one change at a time, through 3715 or an earlier end. Of 270 inherited-A cases, 35 reached 778 in deceleration at −350 or faster on 3639 and 54 pushed on 1189. No push on 1189 had magnitude 306 or greater. The 270 A-up cases had neither result. Neither history recorded the T11 contact pair, a box break, the box star or a pickup in the tested continuations.

## What Rocq verifies

[NeutralLanding.v](../proofs/NeutralLanding.v) matches the actual JP and US freefall landing call and the start of the common landing handler. The Clight execution shows that with analog bit 0 clear and the signed speed comparison against +16 false, the first branch stores zero in vertical velocity. It preserves the loads at the X velocity, Z velocity, signed forward speed and facing offsets. This explains why a large negative value can carry sideways motion into a ground step with no landing friction. A held A button can coexist with zero analog input.

The theorem assumes the stated memory layout, loads and writable vertical velocity. It starts after the landing cancellation checks and stops before the ground call. The three-update timing, controller access and actual displacements above come from JP replay. This module is part of the [PSS capstone](../proofs/MainTheorem.v).

## Reproduce

From the workspace after building the local JP runtime, run

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$study = "$fork/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $python -B "$study/alternate_landing.py" $movie
& $python -B "$study/neutral_position.py" $movie --menu --screen
```

In Ubuntu from the PSS project directory, run

```bash
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.NeutralLanding neutral_landing_checked
```
