"""Example JP searches. Control schedules start after the completed checkpoint."""
from controller_starts import STARTS


def cases():
    def demo(key,ticks,program="",**options):
        return dict(start=key,history="both",ticks=ticks,program=program,**options)
    queries=[
        demo("kick-punch",4,"1 CU,B+CU -34 -128"),
        demo("neutral-3626",3,"1 - 7,8 0"),
        demo("delayed-slide",2,"1 - -120,120 0"),
        demo("braking-b",2,"1 -,B -120,120 0"),
        demo("freefall-1136",4,"1 -,B,Z -120,120 0"),
        demo("charge-982",4,rank="magnitude"),
        demo("rear-aim",3,"1 -,CU,B+CU -128,11 -128,-39",keep=6),
        demo("lip-landing",4,"1 CU 12:14 -21"),
        demo("approach-1191",74,"1 CU -62:-58 -128",order="997 1191",rank="earliest",keep=2),
        demo("natural-1191",5,"1 -,CU,B,Z -100,0,100 0",after=5),
        demo("fast-5057",4,"1 -,B,CU,B+CU -100,0,100 0",after=4),
        demo("early-770",89,"89 base",after=89),
        demo("prepared-t11",174,rank="earliest",after=174),
    ]
    assert {q["start"] for q in queries}==set(STARTS)
    return {q["start"]:dict(**STARTS[q["start"]],query=q) for q in queries}
