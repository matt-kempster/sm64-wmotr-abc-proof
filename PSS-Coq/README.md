# Princess’s Secret Slide

**[Guide to all known T11 routes](less-than-one-a-press/docs/t11-routes.md)** — Compare the controller approaches, assisted finishes and proof requirements for each route. The [offline chart generator](less-than-one-a-press/docs/t11-map.py) uses the recorded wall positions and speeds.

The [active study](less-than-one-a-press/README.md) asks whether Mario can break the box and collect its own star with zero new A presses. A can be released or already held when Mario enters the slide. The route remains open.

- [Speed limits and entry conditions](less-than-one-a-press/docs/speed.md) gives the ten surveyed cases and the scope of the Coq proof. The global maximum remains open.
- [Floor 982](less-than-one-a-press/instrumentation/east-charge/README.md) shows how to enter the lower east charge and reach −401.120728 with A released or continuously held.
- [Finish-room turns from 982](less-than-one-a-press/instrumentation/early-turn/README.md) compares the earlier platform turn with the faster back-wall return. The platform saves three updates but costs 18.61 speed at the chute mouth.
- [Joining the wall sequence](less-than-one-a-press/instrumentation/sequence-entry/README.md) records a controller-only 1044 → 1186 → 1041 → 1189 return and five conditional pickups from positions reached from 982.
- [Turning east before 1135](less-than-one-a-press/instrumentation/early-east/README.md) gives three controller routes to 1189. One gets within 0.196 units of the working bounce. All three miss the T11 launch.
- [Lower-speed T11 finishes](less-than-one-a-press/instrumentation/lower-t11/README.md) records a prepared +306.048 launch and an assisted pickup from a reachable 1189 position. The new timing lets Mario land two updates after T11.
- [Approaching 1189 from floor 982](less-than-one-a-press/instrumentation/incoming-1189/README.md) shows a controller route to a usable position at −314.473. Changing only Mario’s facing there by about 91° yields the T11 launch and the box star in JP. The turn remains open.
- [Feeding 1041 from wall 1008](less-than-one-a-press/instrumentation/feed-1041/README.md) records two routes ending their earlier bounce on 1008 and a faster +306.150 arrival via the shared 1008/1009 rail. Two assisted finishes collect the box star. The controller approaches leave 1041 in the wrong direction.
- [Bypassing 1041 via wall 1192](less-than-one-a-press/instrumentation/bypass-1192/README.md) gives a direct controller route to the T11 corner and three routes to 1189. The direct launch and box-star pickup still need a change to speed and facing.
- [Floor 1023 after the Z recovery](less-than-one-a-press/instrumentation/rail-1023/README.md) records four landings, tests steering and checks a single-wall reset against the two generated maps.
- [Project guide](less-than-one-a-press/docs/guide.md) covers the build, replays and evidence.
- [Speed buildup](less-than-one-a-press/hsg/README.md) covers the lower rail, returns and alternative spots.
- [Upper road and wall 1044](less-than-one-a-press/hsg/upper-alternatives/README.md) covers the approaches to the reflection sequence.

nim identified the T11 overlap. Kieran made the T11 and high-speed reference recordings. This repository preserves the research notes, new controller sequences, observations and checks. Supply any required originals separately.

The active directory follows the SSL-Coq layout. [old-proofs](old-proofs/README.md) is reserved for retired proof work.
