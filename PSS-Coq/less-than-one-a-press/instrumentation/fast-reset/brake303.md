# Can braking carry +303 into an airborne butt slide?

**No release in this search left the ground.** The crouch-slide trick restores a large velocity vector when braking begins, but on these floor 982 returns the vector points backward relative to Mario. The distinction between forward speed and horizontal magnitude matters before and after a collision.

## Inherited-A controller test

The [JP replay](brake303.py) uses Kieran’s opening through the ordinary PSS window warp after castle setup and the controller charge on 982. It keeps A held and branches only on actual inputs. Starting with 34 schedules, including the [west gap](west-gap.md), [rear walk](regain3629.md) and [new braking cases](fresh_slide.md), it selects walking polls from 3601 onward with speed magnitude above 305 and no pending first-person request. Try Z and C-up at 71 sticks, either now or after a neutral update if that leaves fast deceleration. Keep centering through the brake carry. Try a separate centered B press on each retained braking poll above 295 in magnitude, then measure one further neutral movement when B executes butt slide.

The replay groups by visible pose, floor, action state, inputs, camera yaw and flags, and stored slide vector and yaw. This grouping and the sampled timing and sticks can miss other histories. The resulting counts include 352 walking states and 43 extra delayed starts.

| Result | Count |
|---|---:|
| Z with C-up trials | 28,045 |
| Crouch slide at end of that poll | 5,909 |
| Fast braking on next poll | 3,675 |
| Retained braking sites tested with B | 16,549 |
| Braking → moving punch → butt slide in one poll | 12,731 |
| Of those, signed speed below −303 | 12,684 |
| Of those 12,731, horizontal magnitude above 303 after all collisions | 11,779 |
| Positive signed speed on that first slide, or launch in either update | 0 |

The strongest centered B movement ended with horizontal magnitude 346.537. A further neutral movement peaked at 97.281 across the 12,731 cases. Without B, 2,522 of the braking runs ended in ordinary freefall and 1,153 stopped braking on the ground.

**Example.** Use the [west walk named position](regain3629.py) through 3626. Press Z and C-up with (−117, −23) on 3627, then center for 29 polls. At 3656 Mario is braking on 1424 at X −4982.524, Z −4648.649, speed −322.999 and facing −4901. B with the stick centered on 3657 starts butt slide and leaves him grounded on 1429. The displayed forward speed is −314.184 while the actual horizontal vector is already down to 90. Center again and the forward speed becomes positive at only +89.247.

## How much can changing the B stick do?

The [calculator](brake303.cpp) starts from the actual position, velocity, signed speed and facing when the game dispatches butt slide on each successful B transition. Braking has already restored the velocity from the signed speed. The centered control reproduces all 12,731 ending positions and signed speeds exactly. The screen applies very slippery sliding, static floor and wall tests, and up to four ground quarters. It varies intended angle relative to slide yaw over all 4,096 table bins at full magnitude, 128 bins each at one-quarter, one-half and three-quarter magnitude, and centered. These are intended inputs, with no claim that each can be achieved by the controller.

Of **57,047,611** modeled first movements, 56,272,739 had signed speed below −303, none were positive and none went airborne. The smallest separation between incoming facing and the updated slide vector was 32,185 yaw units, close to the full backward separation of 32,768. This is well beyond the 16,384 threshold for a negative forward speed. The peak modeled magnitude was 353.609. I would change how Mario enters braking or sliding before tuning the stick on B again. This finite search leaves other approaches and untested inputs open.

Run from the workspace root in PowerShell.

~~~powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$f = "$p/instrumentation/fast-reset"
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$f/brake303.py" build/pss-tyler/into1044/fast44.m64 "$p/build/brake303.rows"
~~~

Then run from the workspace root in Ubuntu-24.04 using the existing static JP geometry.

~~~bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$p/instrumentation/fast-reset/brake303.cpp" -o "$p/build/brake303"
cd build/pss-tyler/corner-study
"../../../$p/build/brake303" "../../../$p/build/brake303.rows"
~~~
