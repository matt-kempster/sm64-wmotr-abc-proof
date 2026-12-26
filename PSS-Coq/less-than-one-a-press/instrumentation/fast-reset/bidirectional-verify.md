# Checking a join with the JP controller

**A match on floor 1509 can still miss the star.** On the direct line Mario reaches X 1221.522 and Z −5667.026 to within 0.001, with exactly +316.587463 speed to six places. He faces +8508. The [assisted comparison](front1191.md#the-direct-finish) collects with A held after supplying a facing from −14032 through −14017. That leaves at least 22,525 yaw units to explain.

The [validator](bidirectional_verify.py) restores the [forward route](bidirectional_forward.py) through the selected sample and only changes controller inputs thereafter. It uses Kieran’s opening with a castle setup prepared before the ordinary PSS warp. A is inherited or stays up throughout PSS. No supplied position, action, camera, facing or speed is copied into the JP replay.

## Reproduce

Generate `forward.json` and the search’s `candidates.json` first. From the workspace root use the local Wafel interpreter. The second invocation runs independent controls using only the forward file.

```powershell
$probe = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/bidirectional_verify.py'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = 'build/pss-tyler/into1044/fast44.m64'
& $py -B $probe $movie
& $py -B $probe $movie --smoke
```

The outputs are `verification.json` and `verify-smoke.json` under `build/pss-tyler/bidirectional`. Use `--forward`, `--candidates` and `--out` for alternative paths. A test in the input’s `candidates` list can look like this.

```json
{
  "id": "two-turn-control",
  "route": "stick-42-held",
  "kind": "control",
  "sample": 3690,
  "steps": 6,
  "walls": [1042, 1189],
  "target": {"id": "control", "speed": 291.17120361328125, "yaw": [-10089, -10089]}
}
```

The first attempt keeps the route’s controls for the next six updates, centering any missing polls. Thirty more replace the first two to four inputs with the [standard menu](controller_transitions.py). A replacement can extend past the endpoint into the finish. The scoring time stays fixed at sample + steps.

* `matched` tests every specified endpoint field. XZ uses horizontal distance and `xz_tol`. Y and signed speed use `y_tol` and `speed_tol`. Tolerances default to zero. Facing can be one signed yaw or an inclusive interval, including across the wrap. Action, floor and any requested wall or camera bits must agree.
* `joined` also requires the exact list of ordinary turn IDs if supplied. The replay stores each turn’s time, all pushes through the endpoint, later turns, endpoint velocity components and the replacement pads. A control join checks the calculator against a known trajectory. It makes no claim about reaching the star.
* Every attempt continues until the suffix ends or Mario leaves the course. The [observer](controller_observe.py) checks nim’s 903 → 1034/1038 pushes at the same contact and marks an airborne pair as a launch. A box-star result requires the box breaking, its own child appearing, then Mario using that star in pickup. `via_t11` additionally requires a prior launch. An early pickup outside this order does not count.

For `direct1509`, use the 174 polls starting with center from the direct comparison. For `exit1189`, use four centered polls followed by the 173-poll [1189 finish](exit1041.md). The archived approaches have different camera and slide yaw. Set `target.tail` to 1512, 1041 or 1189 to choose a stick schedule, otherwise the closest requested XZ among the three comparisons selects it. Both finish types add ten centered polls. Controls use ten centered polls only. An explicit list of `target.pads` triples overrides the suffix.

## Independent controls

Both A histories gave the following results. Each cell counts attempts per A history, including the original.

| Start → endpoint | Expected local result | Matches out of 31 |
| --- | --- | ---: |
| 1190 on 3690 → 3694 | Turn at 1042, yaw −11561 | 31 |
| 1190 on 3690 → 3696 | 1042 → 1189, +291.171 and yaw −10089 | 31 |
| Rear corner 3643 → 3645 | Replay the corresponding branch for that A history | 3 |
| Floor 984 on 3744 → 3746 | Airborne butt slide at +234.349915 | 1 |
| Upper arch slide 2102 → 2104 | Original slide endpoint | 1 |

Each of the ten original controls reproduced its complete recorded endpoint. On the two separate finish comparisons per A history, starting at 3672 on the direct line and 3679 on the 1512 approach, none of 124 attempts reached the requested state or triggered an airborne pair. These finite checks leave other timings and earlier inputs open.
