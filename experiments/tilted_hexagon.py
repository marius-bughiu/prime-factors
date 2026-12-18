"""Generate one short stationary direction per public slope by Gauss reduction."""
from functools import lru_cache
from math import isqrt


@lru_cache(maxsize=1)
def radius(m):
    """The least positive R satisfying 16*R**2 >= 3*m."""
    if m < 1:
        raise ValueError('require positive m')
    return isqrt((3*m-1)//16)+1


def parameters(m,P):
    R, L = radius(m), 24*m*m
    W = 103*R*P//(50*L)
    H = (W+1)//2+1
    assert 4*R < 12*m and 6*m < R*(32*R+2)
    assert 103*R*P < 50*L*(2*H-1)
    return R,L,H


def extent(m, P, n, stretch=1):
    """Use the exact public shortfall and a vertical scale fixed before search."""
    if (P < 1 or not isinstance(stretch, int) or stretch < 1
            or not 0 < 2*stretch*(P*P-n) <= P*P):
        raise ValueError('stretch must be supported by the product and prime size bound')
    R, L = radius(m*stretch), 24*m*m
    if 4*R >= 12*m:
        raise ValueError('scaled hexagon is too wide for this small modulus')
    W = 103*R*(P*P-n)//(25*stretch*P*L)
    H = (W+1)//2+1
    assert 6*m*stretch < R*(32*R+2)
    assert 103*R*(P*P-n) < 25*stretch*P*L*(2*H-1)
    return R, L, H


def row_span(a, t, R, H, stretch=1, bins=1):
    """Return the nested hexagon number and the last usable offset in this row."""
    weight = max(12*stretch*abs(a-t), abs(a+t)+8*stretch*abs(a-t))
    if (not isinstance(bins, int) or bins < 1 or a <= 0 or H < 1
            or stretch < 1 or not 0 < weight <= 48*R):
        raise ValueError('require positive bins and a valid pair in the weight hexagon')
    level = (bins*weight-1)//(48*R)+1
    return level, (level*(2*H-1)-1)//bins


def _dot(x,y):
    return x[0]*y[0]+64*x[1]*y[1]


def _subtract(x, k, y):
    return x[0]-k*y[0],x[1]-k*y[1]


def _reduce(m,s,stretch=1):
    # In (half sum, half difference) the two basis vectors correspond
    # to (a,t)=(1,s) and (0,12m). Each update is unimodular.
    # Scale the difference coordinate before reducing the basis.
    x,y = ((1+s)//2,stretch*((1-s)//2)),(6*m,-6*m*stretch)
    if _dot(y,y) < _dot(x,x):
        x,y = y,x
    start = _dot(x,x)
    steps = 0
    while True:
        steps += 1
        u,t = _dot(x,x),2*_dot(x,y)
        k = (t+u)//(2*u)
        y = _subtract(y,k,x)
        assert abs(2*_dot(x,y)) <= u
        if _dot(y,y) >= u:
            break
        x,y = y,x
    assert abs(x[0]*y[1]-x[1]*y[0]) == 6*m*stretch
    # Except for a possible final swap, each swap at least halves the
    # squared first norm. Count the last quotient even without a swap.
    assert steps <= start.bit_length()+1
    return x,y,steps


def direction(m,s,*,stretch=1):
    """Return a,t,number of Gauss quotients. The public slope must be odd."""
    if not isinstance(stretch, int) or stretch < 1:
        raise ValueError('positive integral stretch required')
    R = radius(m*stretch)
    if 4*R >= 12*m:
        raise ValueError('scaled hexagon is too wide for this small modulus')
    if s%2 == 0:
        raise ValueError('the congruence at 12 requires an odd slope')
    x,y,steps = _reduce(m,s%(12*m),stretch)
    for c,d in (x,y,_subtract(x,1,y),_subtract(x,-1,y)):
        if abs(d)>2*R or abs(c)+8*abs(d)>24*R:
            continue
        d, rem = divmod(d, stretch)
        assert rem == 0
        a,t = c+d,c-d
        if a<0:
            a,t = -a,-t
        assert 0 < a <= 24*R and (t-s*a)%(12*m) == 0
        return a,t,steps
    raise AssertionError('no short vector in the four guaranteed directions')


def verify():
    from math import prod
    from experiments.sieve_forecast import primes_through
    from experiments.tilted_unordered import parameters as previous

    # A small slope where the first reduced vector falls outside the hexagon.
    assert _reduce(521,691) == ((12,-21),(154,-9),2)
    assert direction(521,691) == (145,163,2)
    checked = 0
    for m in [*range(1,150),385,437,521,1001]:
        R = radius(m)
        for s in range(1,12*m,2):
            a,t,_ = direction(m,s)
            assert abs(a-t) <= 4*R and abs(a+t)+8*abs(a-t) <= 48*R
            checked += 1
    print('odd slopes checked',checked)

    m, P = prod(primes_through(307)[2:]),2**1024
    R,_,H = parameters(m,P)
    _,_,old = previous(m,P)
    assert 1000*(2*H-1) < 809*(2*old-1)
    assert (65*(6*m)**2).bit_length()+1 == 823
    print('radius',R,'height',H,'signed positions saved %',100*(2*old-2*H)/(2*old-1))


if __name__ == '__main__':
    verify()
