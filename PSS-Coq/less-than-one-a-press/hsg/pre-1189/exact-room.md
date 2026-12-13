# Kieran’s exact incoming velocity in the finish room

A controller-only variation of Kieran’s speed-buildup movie reaches the same signed speed and horizontal velocity as sample 5 of his T11 reference. The stock US replay records the match at sample 2049, walking backward at (−5178, −4587, 4691.59375) beside finish-room wall 733. A was released throughout. In the JP replay, the signed speed is −337.845001220703125, with horizontal velocity (+228.41453552246094, −248.92979431152344), exactly matching the reference floats.

The wall constrains the movement. At sample 2048 Mario is already at X = −5178. Over the matching update X stays at −5178, Y stays at −4587, and Z decreases by 248.930 units. The stored +228.415 X component produces zero net X displacement. One neutral controller update later, his position is unchanged and his forward and horizontal speeds are zero. The matching room position is 12,712.18 units in three dimensions from Kieran’s sample 5 near wall 1189.

The [controller changes](exact-room-inputs.csv) replace 42 zero-based input indices in the supplied HSG movie. Use Kieran’s original inputs elsewhere through index 2048, then neutral on index 2049. [Selected stock US samples](exact-room-stock-us.csv) · [JP replay verifier](exact-room-replay.py)
