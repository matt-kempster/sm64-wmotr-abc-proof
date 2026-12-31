/* Tables the drawing code reads and no other linked file defines (TRUST.md 2.4): the power meter's
 * (actors/power_meter, in the real build part of actors/common1.c) and WMotR's sky, BACKGROUND_BELOW_CLOUDS
 * (cloud_floor_skybox.c, which the vendor's tools/skyconv writes).  Textures are zeros: pipeline/segment2_inputs.sh. */
#include <PR/ultratypes.h>
#include <PR/gbi.h>

#include "macros.h"
#include "types.h"
#include "make_const_nonconst.h"

#include "actors/power_meter/model.inc.c"
#include "textures/skyboxes/cloud_floor_skybox.c"
