"""Count actual repeated giant powers after a bounded factor search."""
from collections import Counter,defaultdict
from itertools import combinations
from math import gcd,isqrt,prod
from experiments.tilted_hexagon import direction,parameters
from experiments.tilted_orientation import control
from experiments.tilted_pivot import orient
from experiments.tilted_trace_schedule import local_images

ps=(5,7,11)
selected=(11,7)
m=prod(ps)
M=prod(selected)
P=2**20
R,L,H=parameters(m,P)
images=local_images(selected)

def public(n):
    rows=defaultdict(list)
    for j in range(1,m):
        if gcd(m,j)!=1: continue
        key=j*j%m
        s=(12*((key+1)*pow(12,-1,m)%m)-1)*pow(n,-1,12*m)%(12*m)
        a,t,_=direction(m,s)
        top=max(a*n+t*P*P,a*P*P+t*n)//P
        b=a+t*n
        r=(b+24*((a*j+t*n*pow(j,-1,m*m)-b)*pow(24,-1,m*m)%(m*m)))%L
        C=r+L*((top-r)//L-2*(H-1))
        D,rem=divmod(C*C-4*a*t*n,m*m)
        assert not rem
        sign,h,pivot=orient(a,C,2*H-2,images)
        shift=0
        for ell in selected:
            if a%ell==0: continue
            inv=pow(sign*48*C,-1,ell)
            move=(D*inv-h+int(inv not in images[ell][0]))%ell
            shift+=move*(M//ell)*pow(M//ell,-1,ell)
        shift%=M
        X=b-C
        Y=sign*X+L*(h+shift)
        rows[s].append((j,X,sign,Y,a))
    return rows

def order2(p):
    z=d=p-1
    for v in range(2,isqrt(p)+1):
        if z%v: continue
        while z%v==0:z//=v
        while d%v==0 and pow(2,d//v,p)==1:d//=v
    if z>1 and d%z==0 and pow(2,d//z,p)==1:d//=z
    return d

def examine(rows,f):
    o=order2(f)
    raw,post=o//gcd(o,L),o//gcd(o,L*M)
    cnt=Counter()
    for group in rows.values():
        assert len(group)==8
        bad=gcd(group[0][4],M)
        for (j,X,u,Y,a),(k,A,v,B,b) in combinations(group,2):
            assert a==b
            deltas=[r for r in ps if (j-k)%r]
            rawdist=prod(r*r for r in deltas)
            if X==A:
                cnt['same']+=1
                continue
            assert abs(X-A)<L and (X-A)%(L//rawdist)==0
            cnt['rawPairs']+=1
            if (X-A)%o==0:
                assert raw<rawdist
                assert (j+k)%m == 0
                cnt['rawHits']+=1
            if u!=v:continue
            postdist=bad*prod(r**(2+int(M%r==0 and bad%r!=0)) for r in deltas)
            assert abs(Y-B)<L*M and (Y-B)%(L*M//postdist)==0 and Y!=B
            cnt['postPairs']+=1
            if (Y-B)%o==0:
                assert post<postdist
                cnt['postHits']+=1
                if bad==1:cnt['regularHits']+=1
    return o,raw,post,cnt


def first_return(v,f):
    x=1
    for i in range(1,f):
        x=x*v%f
        if x==1:
            return i
    raise AssertionError('unit missing its full period')


def verify():
    from experiments.tilted_swap import PRIMES, SELECTED
    n=772202781313
    factors,work,_=control(n,P=P,hexagon=True,reflect=True)
    assert prod(factors)==n and len(factors)==2
    assert all(f>1 and all(f%j for j in range(2,isqrt(f)+1)) for f in factors)
    assert (work['outputs'],work['records'],work['order_gcds'],work['pairs'])==(120,104,154,12412)
    print('replay',n,factors,dict(work))
    rows=public(n)
    assert len(rows)==30 and all(len(g)==8 for g in rows.values())
    assert sum(len({x[1] for x in g}) for g in rows.values())==232
    witnesses=[]
    for f in factors:
        o,raw,post,cnt=examine(rows,f)
        v=pow(2,L,f)
        assert first_return(2,f)==o
        assert first_return(v,f)==raw
        assert first_return(pow(v,M,f),f)==post
        raw_max=post_max=0
        for group in rows.values():
            xs={z[1] for z in group}
            ys={(z[2],z[3]) for z in group}
            raw_max=max(raw_max,max(Counter(pow(2,x,f) for x in xs).values()))
            post_max=max(post_max,max(Counter((s,pow(2,y,f)) for s,y in ys).values()))
        assert m**4 < (raw-1)**3 and raw_max<=2
        assert (cnt['rawPairs'],cnt['postPairs'],cnt['same'])==(832,352,8)
        witnesses.append((f,o,raw,post,cnt['rawHits'],cnt['postHits'],raw_max,post_max))
    assert witnesses==[(743881,6199,6199,6199,2,0,2,1),
                       (1038073,43253,6179,6179,0,0,1,1)]
    print('local checks',witnesses)
    # Full size uses only a list of small primes.
    primes=PRIMES
    full=prod(primes)
    selected_period=prod(SELECTED)
    assert (len(primes),len(primes[4:]))==(60,56)
    assert (full**2)**24 < (2**413)**47
    assert ((full//311)**2)**13 < (2**413)**25
    assert (full**2)**2 < (2**540)**3
    a,_,_=parameters(full,2**1024)
    assert 24*a<2**206
    Q=full**2*selected_period
    assert Q**3 < (2**760)**5 and (2**206)**4*Q**5 < (2**760)**9
    print('full modulus',full,'period',selected_period)


if __name__=='__main__':
    verify()
