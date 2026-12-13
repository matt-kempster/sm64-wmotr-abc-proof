# Kieran’s incoming velocity while moving into the chute

Starting at the ordinary PSS spawn, Mario can generate both components of Kieran’s wall-1189 approach while actually traveling in that direction. Keep A released. Use Kieran’s speed-buildup movie through zero-based input 2003, apply the [45 replacement inputs](moving-vector-inputs.csv) on indices 2004–2048, then release the stick. nim identified the T11 overlap, and Kieran developed both reference recordings.

| Stock US sample | Action | Position (X, Y, Z) | Velocity (X, Z) | Signed speed |
| ---: | --- | --- | --- | ---: |
| 2048 | Walking backward | (−6816.176, −4587.000, 4084.887) | (+249.388, −229.541) | −338.945 |
| 2049 | Walking backward | (−6588.539, −4564.919, 3836.805) | (+228.415, −248.930) | −337.845 |
| 2050 | Butt slide | (−6365.709, −4541.787, 3594.889) | (+223.846, −243.019) | −330.402 |
| 2051 | Butt slide | (−6299.615, −4535.095, 3524.063) | (+66.395, −71.149) | −97.316 |

Sample 2049 crosses from the flat finish-room floor onto the uphill chute. The two horizontal velocity floats exactly equal +228.41453552246094 and −248.92979431152344 in the JP replay. Actual displacement is (+227.637695, +22.080566, −248.082275). The stock trace records a wall on sample 2048 and an empty wall field on 2049. The horizontal displacement agrees to within 0.001 units with one quarter-step on the flat and three on the slope, using the slope’s vertical normal component of 0.995463 and the ground-step movement rule.

Sample 2049 is 12,891.73 units in three dimensions from the pre-1189 reference. With neutral input, sample 2050 switches to a butt slide. Its stored slide vector is already (+67.750, −73.553), and the next frame’s movement has signed speed −97.316. Mario eventually returns to the finish room. The box stays closed through sample 2279. [Selected stock US samples](moving-vector-us.csv) · [JP verifier](moving-vector-replay.py)

The JP follow-up checked 200 possible first inputs after the match. It combined all eight subsets of B, Z, and C-up with stick values −127, −64, 0, 64, and 127 on each axis. Each input entered a butt slide. For the second input the stick stayed fixed and the buttons were either held or released. Every branch was still in a butt slide, and the greatest absolute signed speed at sample 2051 was 99.294.
