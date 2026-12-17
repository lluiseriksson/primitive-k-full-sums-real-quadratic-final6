"""Ordered quadratic arithmetic, unit sieve, and independent small joins."""
from math import gcd, isqrt
from bounds import check, limits

UNITS = {37:(5,2),41:(27,10),44:(10,3),57:(131,40),73:(943,250),76:(170,39)}
ONE,ZERO = (1,0),(0,0)


def neg(x):
    return -x[0],-x[1]


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def mul(d,x,y):
    (a,b),(u,v) = x,y
    return a*u+d//4*b*v,a*v+b*u+d%2*b*v


def bar(d,x):
    return x[0]+d%2*x[1],-x[1]


def norm(d,x):
    a,b = x
    return a*a+d%2*a*b-d//4*b*b


def sign(d,x):
    a,b = 2*x[0]+d%2*x[1],x[1]
    if b==0:
        return (a>0)-(a<0)
    if a*b>=0:
        return 1 if b>0 else -1
    return 1 if (a*a>d*b*b)==(a>0) else -1


def absolute(d,x):
    return x if sign(d,x)>=0 else neg(x)


def maxima(d,triple):
    def bigger(x,y):
        return x if sign(d,add(x,neg(y)))>=0 else y
    u,v = ZERO,ZERO
    for x in triple:
        u,v = bigger(u,absolute(d,x)),bigger(v,absolute(d,bar(d,x)))
    return u,v


def height2(d,triple):
    return mul(d,*maxima(d,triple))


def inside(d,triple,s):
    return sign(d,add(height2(d,triple),(-(1<<(2*s)),0)))<=0


def inverse(d,e):
    return bar(d,e) if norm(d,e)==1 else neg(bar(d,e))


def orbit(d,triple):
    e = UNITS[d]
    u,v = maxima(d,triple)
    check(u!=ZERO,'zero triple')
    while sign(d,add(mul(d,e,u),neg(v)))<0 or sign(d,add(u,neg(mul(d,e,v))))>=0:
        unit = e if sign(d,add(u,neg(v)))<0 else inverse(d,e)
        triple = tuple(mul(d,x,unit) for x in triple)
        u,v = maxima(d,triple)
    return max(tuple(sorted(triple)),tuple(sorted(map(neg,triple))))


def coprime(d,x,y):
    (a,b),(u,v) = x,y
    return gcd(norm(d,x),norm(d,y),a*v-b*u,a*(u+d%2*v)-d//4*b*v)==1


def primes(limit):
    flag = bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if flag[p]:
            yield p
            if p*p<=limit:
                flag[p*p::p] = bytes((limit-p*p)//p+1)


def splitting(d,p):
    if p==2:
        return 1 if d%8==1 else 0 if d%2==0 else -1
    v = pow(d,(p-1)//2,p)
    return -1 if v==p-1 else v


def iroot(x,e):
    a,b = 0,1<<((x.bit_length()+e-1)//e)
    while a+1<b:
        u = (a+b)//2
        if u**e<=x:
            a = u
        else:
            b = u
    return a


def euler(d,s,histogram=None):
    # Euler factors are obtained directly from the splitting symbols.
    cap = 1<<(2*s)
    limit = iroot(cap,5)
    factors = []
    for p in primes(limit):
        v = splitting(d,p)
        if v<0:
            if p*p<=limit:
                factors.append(p*p)
        else:
            factors.extend([p]*(1+v))
    factors.sort()
    # Precompute the first admissible powers.
    powers = [q**5 for q in factors]
    def terms(i,n):
        yield n
        for j in range(i,len(factors)):
            y = n*powers[j]
            if y>cap:
                break
            while y<=cap:
                yield from terms(j+1,y)
                y *= factors[j]
    count,total = 0,0
    for a in terms(0,1):
        if histogram is not None:
            histogram[a] -= 1
        count += 1
        total += a
    return len(factors),count,total%(1<<64)


def small_prime_generators(d,limit):
    # Search by norm equations. A solution of norm +/-p generates
    # a prime above p. For the split case use its conjugate as well.
    for p in primes(limit):
        kind = splitting(d,p)
        if kind<0:
            if p*p<=limit:
                yield (p,0)
            continue
        for b in range(1,1+isqrt(8836*p//d)):
            for u in (-4*p,4*p):
                z = d*b*b+u
                if z>=0 and isqrt(z)**2==z and (isqrt(z)-d%2*b)%2==0:
                    x = ((isqrt(z)-d%2*b)//2,b)
                    check(abs(norm(d,x))==p,'generator')
                    yield x
                    if kind==1:
                        check(coprime(d,x,bar(d,x)),'split')
                        yield bar(d,x)
                    break
            else:
                continue
            break
        else:
            raise ArithmeticError(('missing generator',d,p))


def depth(d,triple):
    orders = []
    for x in triple:
        check(x!=ZERO,'zero entry')
        n = abs(norm(d,x))
        # Used only after normalization on the small output list.
        for pi in small_prime_generators(d,min(n,10000)):
            q = norm(d,pi)
            e = 0
            while n%q==0:
                a,b = mul(d,x,bar(d,pi))
                if a%q or b%q:
                    break
                x = a//q,b//q
                n //= abs(q)
                e += 1
            if e:
                orders.append(e)
            if n==1:
                break
        check(n==1,('unresolved prime in hit',x,n))
    return min(orders,default=None)


def residual(n):
    check(n>0,'positive norm')
    # Isolate a coprime factor in the two large trace exceptions.
    f = 45848063
    if n%f==0 and gcd(n//f,f)==1:
        check(all(f%j for j in range(2,1+iroot(f,5))),'factor test')
        return False
    for p in primes(5000):
        if n==1:
            return True
        if p**10>n:
            return any(iroot(n,j)**j==n for j in range(5,n.bit_length()))
        e = 0
        while n%p==0:
            e += 1
            n //= p
        if 0<e<5:
            return False
    raise ArithmeticError('trial bound')


def unit_sieve(d):
    e = UNITS[d]
    check(abs(norm(d,e))==1 and sign(d,add(e,(-1,0)))==1,'unit')
    for b in range(1,357):
        for delta in (-4,4):
            u = d*b*b+delta
            r = isqrt(u)
            if r*r==u and (r-d%2*b)%2==0:
                x = (r-d%2*b)//2,b
                check(sign(d,add(x,neg(e)))>=0,'fundamental')
    check(sign(d,add(e,(-2137,0)))<0,'unit size')
    s = limits(d,5)[1]
    n,x = 0,ONE
    out,survivors = set(),[]
    while sign(d,add(x,(-(1<<(2*s)),0)))<0:
        for sigma,y in [(1,x),(-1,neg(x))]:
            t = (ONE,y,neg(add(ONE,y)))
            if t[2]==ZERO:
                continue
            a = abs(norm(d,t[2]))
            if residual(a):
                survivors.append((n,sigma,a))
                e0 = depth(d,t)
                if (e0 is None or e0>=5) and sign(d,add(height2(d,t),(-(1<<(2*s)),0)))<0:
                    out.add(orbit(d,t))
        x = mul(d,x,e)
        n += 1
    return n,survivors,out


def small_join(d,s):
    # Independent generator construction: all ordered products of powers
    # 5,6,7,8,9 of arbitrary reduced elements (not just primes).
    bound = 1<<(2*s)
    reduced = {ONE}
    for j in range(5,10):
        h = iroot(bound,j)
        r = isqrt(2209*h)+1
        powers = set()
        for a in range(-r,r+1):
            for b in range(-(r//3),r//3+1):
                x = a,b
                if 1<=abs(norm(d,x))<=h and orbit(d,(x,))==(x,):
                    y = ONE
                    for _ in range(j):
                        y = mul(d,x,y)
                    powers.add(y)
        reduced = {orbit(d,(mul(d,x,y),))[0] for x in reduced for y in powers
                   if abs(norm(d,x)*norm(d,y))<=bound}
    check(len(reduced)==euler(d,s)[1],'small generators')
    box = set()
    for x in reduced:
        for u in (UNITS[d],inverse(d,UNITS[d])):
            y = x
            while all(sign(d,add(v,(-47*(1<<s),0)))<=0 for v in maxima(d,(y,))):
                box.update((y,neg(y)))
                y = mul(d,y,u)
    result = set()
    for x in box:
        for y in box:
            z = neg(add(x,y))
            if z in box and coprime(d,x,y) and inside(d,(x,y,z),s):
                result.add(orbit(d,(x,y,z)))
    return result


