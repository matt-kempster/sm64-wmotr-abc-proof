/* game/main.c:394 exec_display_list, alone: the rest of main.c is the thread code, outside the link.
 * The function is the vendor text (the Makefile compares the two and stops on a difference); the
 * three globals it touches are main.c:35, :48 and :50. */
#include <ultra64.h>
#include "sm64.h"
#include "game/main.h"

#define MESG_START_GFX_SPTASK 103 /* main.c:20 */

OSMesgQueue gIntrMesgQueue;
struct SPTask *sCurrentDisplaySPTask = NULL;
struct SPTask *sNextDisplaySPTask = NULL;

void exec_display_list(struct SPTask *spTask) {
    if (spTask != NULL) {
        osWritebackDCacheAll();
        spTask->state = SPTASK_STATE_NOT_STARTED;
        if (sCurrentDisplaySPTask == NULL) {
            sCurrentDisplaySPTask = spTask;
            sNextDisplaySPTask = NULL;
            osSendMesg(&gIntrMesgQueue, (OSMesg) MESG_START_GFX_SPTASK, OS_MESG_NOBLOCK);
        } else {
            sNextDisplaySPTask = spTask;
        }
    }
}
