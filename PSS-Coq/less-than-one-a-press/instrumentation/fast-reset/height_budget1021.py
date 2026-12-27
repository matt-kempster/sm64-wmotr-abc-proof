"""Rational airtime calculator for the two Lift1021 proof regions.

The stick histories are in return1021.py and clearance1021.py. No position
here is assigned to the game. These are necessary conditions, not routes.
"""
from fractions import Fraction as Q


def debit(distance):
    # 15 units of yaw table truncation. The cosine estimate is clipped
    # at 12800. Use only the first 30 polls of the total lost projection.
    return sum(Q((2200+4*j)*min(12785,max(0,distance-15-513*j))**2,6200000000)
               for j in range(1,31))


def upper(n,v,z,discount):
    return z+500+n*v+Q(2,25)*n*(n+1)-(discount if n>=30 else 0)


def first(v,z,discount):
    return next(n for n in range(301) if upper(n,v,z,discount)>=5400)


def drop(j):
    return 2*j*(j-1) if j<=19 else 75*j-741


def rebound_drop(j):
    return Q(4*j*(j-1)-75*j if j<=29 else 150*j-3277,2)


def minimum_y(k):
    # Optimize contact timing in SkipDistance.heights. Both contacts
    # receive 80 vertical units. Do not require a triangle at either point.
    options=[(-4587-80+drop(k-1),k,0)]
    for n in range(1,k):
        m=k-n
        b=-4587-80-Q(75,2)+rebound_drop(m-1)
        options.append((b-80+drop(n-1),n,m))
    return min(options)


def run():
    # Cap values are rounded outward to match the Rocq hypotheses.
    for d,v,z,k in [(16600,Q(8883,100),-5707,118),(16000,Q(90),-5700,116)]:
        loss=debit(d)
        earliest=first(v,z,loss)
        assert earliest==k and first(v,z,int(loss))==k
        print('region',d,float(v),z,'Z debit',float(loss),'first possible poll',k)
        print('upper Z at preceding poll',float(upper(k-1,v,z,loss)))
        print('relaxed Y and leg lengths',minimum_y(k))
    y=Q(-2547.570068359375)
    assert minimum_y(118)==(1536,20,98)
    print('increase ignoring timer',float(1536-y))
    assert max(-rebound_drop(i) for i in range(31))==195
    assert drop(30)==1509
    print('last possible poll with low road at 30',30+(-1387+502+7314)//75)
    print('Y needed at 30 on high road',3584-80)
    print('launch Y if already bounced',3584-80-80-195)
    print('launch Y if no earlier bounce',3584-80+drop(30))


if __name__=='__main__':
    run()
