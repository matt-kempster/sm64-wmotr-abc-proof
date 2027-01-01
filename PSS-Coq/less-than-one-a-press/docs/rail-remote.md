# Can floor 1512 supply either flight toward nim’s second reset?

**The investigated 1512 approach is closed in the ordinary two-flight model, even allowing remote slides.** The fast approaches never take off. The slower ones cannot reach the speed target even if we give them the full duration of both flights. The same first-step test also eliminates the fastest remaining starting group on 1509. Two other starting groups on 1509 remain open.

We are trying to land on 1033 with a spent bounce so Mario can slide off it and join the successful finish. Credit goes to nim for T11, Kieran for the original recordings and BBMaths for suggesting cuboids. This comparison uses the archived return projections and static geometry. No emulator tests, supplied starts or new controller runs were used.

## What changed since the last comparison?

The [first comparison](rail-all.md) allowed the results of different ground quarters and wall contacts to occupy the same large box. The box included possible departures far enough off the road to attempt a first flight. That is why the calculator could previously report a *second* takeoff without establishing a first one.

This time we start before the original slide movement. The search returns to the same 402,571 archived records and 27,125,855 ground projections. Of the 1,011 positive-speed projections in the inclusive facing range −12597 to −12591, **337 select 1512**. The same 337 were on it before the body pushes. Every initial gap was zero. No record changed to or from 1512 at that poll.

| Facing | Original fast group 54 | Additional slower projections |
|---|---:|---:|
| −12597 | 60 | 24 |
| −12596 | 62 | 0 |
| −12595 | 0 | 0 |
| −12594 | 63 | 3 |
| −12593 | 16 | 0 |
| −12592 | 0 | 29 |
| −12591 | 57 | 23 |
| **Total** | **258** | **79** |

A blank heading in the archive says nothing about its availability from other inputs. Multiple recorded histories can also share an endpoint. The 258 projections in the fast group represent 257 distinct endpoints.

## Why none of the 258 can start the first flight

For the entire group, the starting point lies within X 1506.07–1508.47, Y −2266.51 to −2265.43 and Z −5305.16 to −5294.66. Incoming speed lies between +291.742 and +291.884. The older **+292.936** number is a ceiling after the first slide.

The game computes one velocity for this movement. Keep both components in the same small velocity box for all four quarters. Still allow each new support to change the normal used for the next quarter. After both wall queries, check every intersected integer X/Z column in game order. The result below rounds gap ceilings upward. Different quarters can attain their upper estimates at different positions.

| Ground quarter | Possible selected floors | Gap ceiling |
|---|---|---:|
| 1 | 1512 | 6.877 |
| 2 | 1514, 1516 | 3.847 |
| 3 | 1516 | 1.530 |
| 4 | 1516 | 0.760 |

The departure test needs **more than 100** units above the new selected floor. None of the four quarters comes close. This excludes every later timing for this group at once. No minimum speed cutoff was needed for this part.

## How remote sliding fits in

A [remote slide](remote-slide.md) uses a floor the game can still find below Mario. A wall push can change his X and Z while leaving his feet at the old height. That can put the selected slope more than 100 units below him. A missing floor is a different branch.

On this route Mario would have used his first bounce and then landed in butt slide. The ground action can use the lower floor’s slope, even with the off-floor flag set. In a freefall **landing**, entry into sliding instead depends on the order of the landing checks and on the downhill-facing test for butt slide. Pressing a button in ordinary midair freefall does not request a remote slide.

The new [calculator](../instrumentation/fast-reset/rail_remote.cpp) distinguishes three events.

1. Start from possible landing tiles on the static mesh. Apply the two body wall queries. Look up the support in the resulting X/Z column, including the two flat death-plane triangles. Retain feet Y separately from support Y.
2. Split the heights at the game’s binary32 comparison `feetY > floorY + 100`. Equality belongs to the nearby case. Keep both branches where a cuboid straddles the boundary. Compute the gain and turn allowance with that selected slope. The same floor ID can appear in both classes.
3. Test for departure again after movement. At the original launch we check the actual ground quarters. For the **intermediate** slide we grant an immediate departure wherever the speed and height test permits one. This deliberately favors the route. A remote start alone does not guarantee a new takeoff.

The height cover includes possible intermediate landings from −2765 to −2000. Lower landings cannot regain rail height even with 238 units on the ground and 166 in the air. Higher ones exceed what these first flights can reach. We retain 86 possible nearby and 43 possible remote supports before checking a particular group’s speed and timing. Both 1652 and 1653 occur in the remote list. The presence of a triangle says nothing by itself about reaching that location.

## Why the other 79 fail even with a remote slide

The fourth quarter still allows a drop over 1653 in the enlarged boxes. Give Mario that departure for free. The speed ceiling there is **+287.818**. Rocq’s [steering bound](rail-all-proof.md) permits at most **+9.181** net gain over 60 ordinary air updates, even with no steering cost. The largest ground gains after the body queries, including rounding allowances, are +3.322 on nearby 1028 and +3.063 on remote 1505. Even 287.818 + 9.181 + 3.322 gives just **300.321**, below the easy target of 300.500.

Now retain the fourth-quarter Y range, the two flight lengths and the heading cost. For each flight, allow the first contact on any update before the landing. Include all four quarters for each contact. This covers **841 pairs of lengths and 189,225 bounce schedules**. The computation encloses contact quarters and possible floor snaps in intervals. It does not claim 189,225 controller replays.

| Target on 1033 | Necessary speed | Nearby ceiling | Remote ceiling |
|---|---:|---:|---:|
| Whole rail at yaw −14322 to −13298 | +300.500 | +300.168 | +299.909 |
| Recorded landing region at yaw −13872 to −13857 | +301.079 | +300.166 | +299.907 |

The largest bounds use 29 air updates followed by 30. Neither class can supply the required speed. Even if the ground slide can depart immediately, it cannot rescue these projections.

## What remains of the original 105 starting groups?

The previous geometry pass excluded 101 groups. The new first-departure check excludes groups 54 and 38, leaving **two of 105**. Both start on 1509. The table counts projections in boxes that can still drop, not successful starts.

| Group | Initial yaw | Projections in surviving boxes | Possible first departure |
|---|---:|---:|---|
| 33 | −10415 to −10269 | 504 of 529 | Quarter 4 |
| 35 | −10201 to −10108 | 2,464 of 2,464 | Quarter 4 |
| 38 | −6942 to −6644 | 0 of 3,214 | No quarter exceeds 6.271 gap |
| 54 | −12597 to −12591 | 0 of 258 | No quarter exceeds 6.877 gap |

For 33 and 35, split starting positions on a four-unit grid and velocity components in two-unit intervals. Discard velocities inconsistent with the speed magnitude before the stored-vector cap, granting slack below the verified +280.819 requirement and above each launch ceiling. For 38 and 54 the full velocity rectangles already fail, with no magnitude restriction.

**Next check.** Start with group 33. It has fewer projected starts to resolve and still has a possible match with the smaller target under the coarse timing test. Keep the fourth-quarter drop and first bounce together. Include the remote branch explicitly. In the slope-only comparison for group 33, 20 supports remain remote candidates for the smaller target, including 1653. Nineteen of those also appear in the nearby list. Subtracting the nearby count from the total would miss most remote possibilities. Group 35 has two especially interesting remote-only slopes for the smaller target, 1479 and 1486. That slope comparison alone cannot reverse an earlier geometry exclusion.

## Scope and verification

The exclusion is conditional on the [ordinary two-flight assumptions](rail-all.md#how-the-calculator-bounds-the-movement) and those archived deceleration projections through sample 3795. It grants a transition into sliding even where controller access is unknown. It allows a perpendicular component of up to 10, in-bounds completed quarters, static support, normal gravity, up to 30 updates per airborne butt slide, one bounce per flight, an immediate intermediate slide and no external lift. Other actions, interrupted movement, longer flights, different histories and different finishes remain open.

The existing [ground guard](../proofs/RailEdge.v), [remote entry](../proofs/RemoteSlide.v), [wall push](../proofs/RemotePush.v), [bounce reset](../proofs/Rail1516.v) and [turn budget](../proofs/RailAll.v) were rechecked with the PSS pipeline. All five checks passed, with 244 of 244 modules linked. The calculator supplies the projection census, wall and floor intervals and timing exclusions. Rocq has not independently executed those searches.

[Recorded output](../instrumentation/fast-reset/rail_remote.txt) · [Arithmetic checker](../instrumentation/fast-reset/rail_remote.py). The output uses 0 for nearby and 1 for remote, target 0 for the whole rail and 1 for the smaller target. Group −1 denotes the other 79. Integer speed limits are in thousandths. The checker recomputes the speed and timing bounds from the saved height intervals. It does not rerun collision geometry.

Run from the PSS proof directory with the [original archive and initial projection CSV](rail-all.md#reproduce-the-result). The Python check can run from the saved output alone.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
  "$f/rail_remote.cpp" -o build/t11-static/rail_remote
(cd build/t11-static && ./rail_remote ../all-departures.csv ../../../../../build/pss-tyler/corner-study) > build/rail_remote.txt
python3 -B "$f/rail_remote.py" build/rail_remote.txt
python3 -B "$f/rail_remote.py"
```

In Ubuntu with the established PSS memory settings, the audit command was

```bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.RailEdge rail_edge_checked PSS.Proofs.RemoteSlide remote_slide_checked \
  PSS.Proofs.RemotePush remote_push_checked PSS.Proofs.Rail1516 rail1516_checked \
  PSS.Proofs.RailAll rail_all_checked
```
