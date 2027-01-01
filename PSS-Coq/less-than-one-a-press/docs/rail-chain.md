# Can two rebounds deliver Mario to nim’s second reset?

**Update.** [Keeping the acceleration and takeoff together](rail-link.md) rules out the 15-air-update example on 1502 below. The tables on this page are the starting point for that comparison. The [first-flight check](rail-first.md) also excludes the intermediate slides on 1506 and 1509 for this launch group. The [complete check for this group](rail1516.md) subsequently closed the remaining ordinary two-flight cases near yaw −9600. See the [expanded search](rail-all.md) for other starting groups.

**The −4196 departure group fails even with a fresh takeoff between two bounces. The first pass left the group near −9600 open.** This is a backward search for ways to join on 1033, skipping the usual first reset on 1510. No controller-only pickup follows from an overlap. No emulator or new supplied state was used.

Credit goes to nim for T11, Kieran for the original recordings and opening inputs, and BBMaths for suggesting cuboids. The [original 1033 landing](join1033.md) and the [six recorded input grids](twin-replay.md) give us a target. The calculator reads geometry, tables and projections of archived return histories. The continuation from the recorded landing is separate evidence.

## What changes when we let Mario land elsewhere?

* The [one-bounce check](rail-wide.md) now covers **18,606** integer X/Z columns on 1033. It rules out all **3,102** timing and facing pairs left by the launch and speed checks at the recorded exit heading. For the 85 facings near −9600, retaining X and Z together matters. Floor 1502 first looks close enough along Z. In the right X strip it is at least 208.47 units away along Z.
* The [action comparison](rail-actions.md) explains how freefall and jump kick can feed a ground slide on 1033. The closer speed bound belongs to a rollout. Even giving Mario the choice of any position, a generous launch and +0.16 speed per air movement, he leaves at most at +300.285 facing −13810. Within 1,536 yaw units either way the ceiling rises to +301.674. The known exit is +302.046539. The calculation uses +302 as a slightly easier target.
* A timer change to freefall with no prior bounce takes at least 31 air movements. The height test requires the projected ground endpoint to be at Y −1169 or higher even with 238 extra units before launch. The best ceiling for the central heading comes from a +269.884 approach facing −70. Turning toward 1033 consumes stick input that could have provided acceleration. The check permits +259.839 before the final slide and +261.639 afterward. This includes up to 1.800 on the last update because freefall can carry a sideways component. A plain airborne butt slide has a smaller allowance of 1.414.

The recorded finish may have cheaper alternatives. None of those numbers is a global minimum for T11.

## Where can the second bounce happen?

[RailRepeat.v](../proofs/RailRepeat.v) checks the landing branch in the JP and US generated code. After a bounce the final store writes one to the action state and leaves the timer and the checked horizontal fields unchanged. With that one still present at the next landing, the code skips the fall and slope checks and selects the call for grounded butt slide. If the slope comparison is reached with the normal of 1033, it too fails. Its vertical component is about 0.970959 and the threshold is about 0.984808.

These are local Clight executions with explicit memory, layout and operand conditions. They cover the store, tests and choice of call. They leave the engine’s selection of the floor, intervening execution, the call itself and legal arrival open. The [fresh action proof](../proofs/FreshSlide.v) checks the final writes that reset the state and timer when an action is set. A bounce by itself does not start a fresh timer in airborne butt slide.

So the [new search](../instrumentation/fast-reset/rail1033_chain.cpp) looks for two separate airborne butt slides.

1. Leave an earlier support and bounce on a flat enough surface B1. Land again at L after **t** total air updates.
2. On the very next ground update, allow Mario to leave on any quarter. His stored speed may be capped after the motion vector for this update has been written. Give him that whole uncapped movement.
3. In this fresh action, bounce on B2 after **f** air updates. Land on 1033 **n** air updates later, on quarter **q**. Keep the speed and facing for the next slide.

For each target there are 1,740 schedules (f, n, q). Each of f and n is at least one, their sum is at most 30 and q ranges from one to four. Also allow 2 through 30 for t. The 30-update limit on each action is a scope choice. The game can keep flying after 30 if a floor is close enough. There is no universal 30-update bound.

## Which combinations survive?

The [saved output](../instrumentation/fast-reset/rail1033_chain.txt) compares two landing targets. The narrow one encloses the measured position and landing speed +301.093201 at yaw −13872 to −13857. The broad one encloses the whole rail and asks for at least +300.5 at yaw −14322 to −13298. This is slightly easier than the +300.586 implied by the ordinary 1.414 exit allowance. The narrow target is inside the broad one. Do not add the counts.

| Departure before the first ground turn | Target | Backward schedules with a flat tile | Also meet the forward cover | Also pass the final yaw and Z check |
|---|---|---:|---:|---:|
| −4196 | Measured | 682 | 88 | **0** |
| −4196 | Whole rail | 1,466 | 268 | **0** |
| −9716 to −9581 | Measured | 682 | 682 | **682** |
| −9716 to −9581 | Whole rail | 1,373 | 1,186 | **1,184** |

Each cell counts distinct (f, n, q) schedules with at least one possible t. The second group has a lower speed ceiling, so its backward covers can be smaller. A schedule can include many floors, timings and incompatible choices of stick.

**Why the −4196 group fails.** The old search identified 105,170 potential departures from the 1518, 1583 and 1584 approaches. Putting them all in one box lets Mario start at Y −1913 and Z −4080 at once. Split them into 12 groups by the upper end of takeoff Y. In the highest group the most negative Z is −2879. In the group reaching −4080 the highest Y is −2098. Even these are rounded outer bounds.

With the combined box, two apparent measured joins on 1541 required t = 18. With the 12 groups, B1 must happen by update four and L by update 14. After that, even the wider target fails. The steering needed to start out moving toward increasing Z and finish facing roughly −13810 leaves too little travel toward negative Z in between. The wall bounds include optional helpful pushes.

**What to investigate near −9600.** The second departure cover comes from the 85 other headings in the [whole-rail one-bounce sweep](rail-wide.md). It spans X 1330 to 1623, Y −2239 to −2221 and Z −5034 to −4886 with launch speed at most +297.616. The two searches reuse these groups as starting regions. A new search allowing two bounces from the outset could uncover additional departures among the original 27 million projections.

One of the shortest remaining backward cuboids for B2 in the measured search is on **floor 1502**. Round its coordinates outwards.

| Field | Necessary range in this calculation |
|---|---|
| Air movements | t = 10 through L, f = 1 to B2, n = 4 to 1033 |
| X | 859 to 1344 |
| Y | −2388 to −2330.28 |
| Z | −6346 to −6019 |
| Signed speed | +300.4349 to +302.6991 |
| Facing | −15924 to −11805 |
| Action | Airborne butt slide with a fresh bounce before contact |

Across the wider target the shortest surviving time is 11 air movements, again with 1502 among the possibilities. These are minima **in the outer covers only**. No launch, contact or pickup at these times has been reproduced. The earlier exclusion of 1502 concerned one bounce without the intervening ground turn.

The [follow-up](rail-link.md) cuts at L. For each possible contact on the first flight keep its support, the floor selected after the body pushes, facing, speed and the actual edge of departure together. In this initial sweep the maximum grade reachable anywhere in the body query region can be paired with any exit edge in the same time group. For example at t = 10 the allowance is +3.322. It may belong to a different part of the road. The follow-up removes many downstream B2 regions at once.

## How the search encloses motion

* Carry X, Y and Z through the two body queries and four air quarters. Model gravity 4, terminal speed −75 and zero vertical speed on takeoff. On the first bounce of each action use half the magnitude of the post-gravity velocity. On a contact allow the floor to move Mario up 81 units or down one. Keep all four contact quarters. Only a normal Y of at least 0.9848077 qualifies for a rebound. Use the 120,185 static support tiles on 465 live surfaces, allowing hidden floors.
* Grant one immediate switch through grounded butt slide. Allow the body to change the floor. Each earlier grounded quarter may change height by −101 to +81. The departure quarter retains the current height. Ignore whether there really is a drop at that edge. Each horizontal ground component may travel up to 111 units per quarter. If the minimum facing cosine exceeds 0.11, a positive speed above 280 still has positive Z after a steering perturbation of 0.051, normalization and at most 10 slope force. In that case allow at least −0.01 for the uncorrected Z movement.
* Assume positive ordinary sliding speeds through +440, bounded intended input, and completed in-bounds quarters without action interruptions, ceiling cancellation, stale-floor landing, dynamic contact or a forced facing change. With at most 60 air updates gaining 0.16 each and at most 10.5 on the intermediate slide, speed must stay above +280 to reach +300.5. The second group also uses the [joint steering and speed limit](rail-window.md) over both air segments. Allow 512 yaw on each ground turn and 513 per air update. At the intermediate slide grant the full largest slope acceleration in all relevant columns plus 0.250. Speeds and turns may still be credited to mutually incompatible movements.
* For wall corrections intersect a conservative per-axis bound with possible ordered contacts in overlapping blocks about 32 units across. When the ordered list overflows, add every potentially helpful correction in the block. Include the unchanged position. For the final segment rewind both air probes and the body probes, intersect B2 by floor and support tile, then bound Z independently using headings allowed from both ends. Gravity and the terminal-speed cap are applied at each actual movement index. Extra position slack is 0.002 per air axis per quarter, 0.01 on the separate Z check.
* These are finite calculator exclusions. Rocq checks individual landing operations and the earlier steering inequality. It does not certify the C++ search, the input archive or a whole-controller upper bound. Longer approaches, more resets, differing exits and other launch histories remain open.

## Reproduction

The selected pipeline audit passed with 239 of 239 modules imported by the main theorem. Both the main theorem and `rail_repeat_checked` reported six allowed foundations. The machine used Coq 8.16.1 and CompCert 3.15 with the established memory cap.

```bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.RailRepeat rail_repeat_checked
```

From the PSS proof directory, with the same local tables and archives as [the earlier sweep](rail-window.md), choose unused output paths. The CSV writer refuses to overwrite an existing file.

```bash
f=instrumentation/fast-reset
for name in rail1033_bounce rail1033_chain; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
    "$f/$name.cpp" -o "build/t11-static/$name"
done
(cd build/t11-static && ./rail1033_bounce ../../../../../build/pss-tyler/corner-study partitions) > build/rail-bins.txt
(cd build/t11-static && ./rail1033_chain far ../far.csv) > build/far.txt
(cd build/t11-static && ./rail1033_chain near ../near.csv) > build/near.txt
python3 -B "$f/rail1033_summary.py" build/rail-bins.txt build/far.csv build/near.csv
```

The CSV keeps one bounding box at B2 per target, t, f, n and floor. It merges final quarters q and includes speed and yaw bounds. Decimal coordinates with nine significant digits round-trip to binary32. The [check](../instrumentation/fast-reset/rail1033_summary.py) verifies the 12 release boxes against the archived sweep, checks unique keys and ordered finite intervals, requires the far table to be empty and reports the shortest remaining times. The near file has 41,615 measured-target rows and 77,352 whole-rail rows. These count different keys from the schedule table.
