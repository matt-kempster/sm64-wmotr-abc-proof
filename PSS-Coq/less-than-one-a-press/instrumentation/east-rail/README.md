# Butt-slide approaches to 982

The [working charge from normal entry](../east-charge/README.md) uses an earlier ledge grab on 895 to obtain a stomach slide. The comparisons here show why arriving at the same position and facing in a butt slide gives a different result.

**Mario can reach the exact position and facing yaw of the prepared slow-start test on floor 982 from the normal slide spawn.** Both A released and A inherited from the castle work in Wafel JP. The direct approach arrives facing forward. A longer branch arrives backward in a butt slide and repeats 12 departures and returns. The high-speed test starts in a different action, a freefall landing.

## How the line works

Use the first 515 expanded polls of [the earlier rail approach](../../normal-entry/rail-top-inputs.csv). Then apply [the new steering sequence](inputs.csv) from poll 516 through 892. A is either absent throughout PSS or continuously held from before the warp. These poll numbers start with the first input after the [normal-entry setup](../../normal-entry/replay.py), independent of Kieran’s movie numbering. The setup places Mario at the castle window and waits for the game to warp him into PSS. All changes inside the slide come from controller inputs.

- **Slow down before T11.** Roll out of the dive slide with B at 516, then brake in the air. Mario lands on floor 895 at +61.513 on 539. The first deliberate excursion beyond the lip helps bring him down to +13.409 on floor 1043 by 580.
- **Cut the bends.** Aim slightly inside the rail at the tightest turns. Mario can leave its top for several updates while still high enough to recover. At 640 he is already on 1032 at +33.556. He is over the death plane at 660 and on 1016 at 680. Another such correction after floor 992 makes the last bend possible.
- **Catch the front.** Mario moves from 983 via 981 onto 982 at poll 883. Hold the raw stick at (−120, 90) for eight updates, then use (−81, 70) at 892. On quarter-step four, wall 768 moves him from Z = −1824.906738 to −1828.

| Poll | Action | Position (X, Y, Z) | Signed speed |
| ---: | --- | --- | ---: |
| 883 | Butt slide | (−5780.801, −3885.222, −2183.481) | +36.057785 |
| 891 | Butt slide | (−5751.609, −3920.852, −1867.539) | +43.081211 |
| 892 | Butt slide | **(−5742, −3925.2431640625, −1828)** | +43.979733 |
| 893 | Butt slide in air, neutral input | (−5739.877, −3925.243, −1837.126) | −37.716328 |
| 895 | Butt slide, neutral input | (−5744.312, −3921.408, −1862.681) | −33.016331 |

The [slow-start test](../entry/README.md) supplies a freefall landing with facing yaw −32768, velocity (+0.02, −4, 0) and zero forward speed. Here at 892 the facing yaw is 2314 and the velocity is (+8.731645, 0, −38.606659). The next signed speed is negative, but Mario is already moving away from the front. The control continues with four neutral sticks to show the difference.

## Reaching the same spot facing backward

Keep the direct line through poll 883. Then use [the backward branch](backward-inputs.csv) through 1066. Hold (−72, 40) from 884 through 948. This takes Mario outside the rail, into backward air knockback at 893, and back uphill. Once he recovers, he slides toward the wall again.

1. At 949 the wall reverses his Z velocity. A short trip outside the rail lets him come back with negative X velocity. As his uphill motion slows, keep moving across the rail toward negative X. This gives Mario time to turn while the slope changes his Z velocity from negative to positive.
2. At 976 he reaches Z = −1828 with facing yaw 16917. He moves along the front while the wall holds Z in place. At 986 his yaw reaches 22037 and the wall reverses Z again.
3. Cross toward positive X while slowing almost to a stop uphill. His speed changes sign again by 1002. At 1015 he leaves the rail backward, then bounces once and settles into a backward butt slide at 1018.

| Poll | Action | Position (X, Y, Z) | Signed speed | Facing yaw |
| ---: | --- | --- | ---: | ---: |
| 1015 | Butt slide in air | (−5741.965, −3925.243, −1828) | −15.930207 | −32747 |
| 1018 | Butt slide | **(−5742, −3925.2431640625, −1828)** | −15.311166 | **−32768** |
| 1019 | Butt slide in air | (−5741.999, −3925.243, −1828) | −16.432487 | −32768 |
| 1022 | Butt slide | (−5742.003, −3925.243, −1828) | −15.851316 | −32736 |
| 1023 | Butt slide in air | (−5741.982, −3925.243, −1828) | −16.971968 | −32717 |

Each [recorded cycle](backward-observations.csv) takes four updates. Mario leaves the edge with vertical velocity 0. He bounces on the first return with +2, rises two units and changes to −2, then lands with −6. From 1018 through 1066 signed speed ranges from −16.971968 to −14.037466.

The bounce costs two extra air updates. On 982 the slope contributes about 1.1215 units of speed per ground update at best. In `update_air_with_turn`, when the speed stays below −16 after stick acceleration, Mario loses at least about 0.85 of backward speed per air update (0.35 drag plus 2, offset by up to 1.5 of stick acceleration). Three such updates cost about 2.55 or more. This explains why the repeated butt-slide bounce is a poor charging action. The calculation estimates the local speed change and gives no global speed limit.

## Alternate route over the pillar

With A released, keep the first 607 samples of Kieran’s high-speed movie, then apply [the pillar inputs](pillar.csv). These sample numbers use the movie convention. Mario lands on 1375 at +94.783 on 636 and catches 992 on 660. That grab faces downhill. The climb starts a forward butt slide at +1.600 on 698. He reaches 982 at +48.801 on 782 and reflects off wall 768 at +51.321 on 793. Use `--pillar MOVIE` with the verifier to include this comparison.

## Reproduction

Run [verify.py](verify.py) with the Wafel JP Python runtime and no arguments. It checks both A histories against the [direct observations](observations.csv) and [backward observations](backward-observations.csv), including floor and wall vertices, the direct push, and all twelve backward cycles. It uses no external movie or savestate.

The steering search used the rail geometry to guide short controller branches in Wafel. The archived sequence can be replayed directly. nim identified T11. Kieran made the high-speed and T11 reference recordings that motivated the alternate charging search.
