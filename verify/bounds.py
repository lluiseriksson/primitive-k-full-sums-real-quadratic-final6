"""Directed rational endpoints for the two spectral comparisons."""
from fractions import Fraction as F
from functools import cache

S = 10**8
R = F(23,18)
T = F(11535,100000)
SHIFT = F(48122,100000)
FIELDS = (37,41,44,57,73,76)
ODD = {37:37,41:41,44:11,57:19,73:73,76:19}
DEBT = (3030790,2517312,2153207,1881325)
PROFILE = [(F(1),F(4,3),1),(F(4,3),F(4),2),(F(4),F(9,2),1)]
# Contact and derivative depths, type, weight in thousandths, lower endpoint.
TESTS = [(1,1,0,436,31262342),(1,1,1,331,14878602),
         (3,2,0,1233,82082528),(3,2,1,1000,35414709),
         (5,4,0,2135,149420226),(5,4,1,1622,69156625),
         (6,5,0,2578,181849129),(6,5,1,1959,84921635),
         (7,6,0,3020,213938527),(7,6,1,2294,100428661),
         (8,7,0,3460,245818291),(8,7,1,2628,115776409),
         (F(7,2),F(5,2),0,1462,99465213),
         (F(9,2),F(7,2),1,1453,61121364),(2,1,1,750,12001123),
         (2,1,0,750,44200000),(F(5,2),1,0,1000,45500000),
         (F(5,2),1,1,500,19000000)]


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


@cache
def series(x):
    y = F(x-1,x+1)
    lo = 2*sum(F(y**j,j) for j in range(1,50,2))
    return lo,lo+F(2*y**51,51*(1-y*y))


@cache
def logq(x):
    x = F(x)
    check(x>0, 'log domain')
    if x<1:
        a,b = logq(F(1,x))
        return -b,-a
    n = 0
    while x>2:
        n += 1
        x = F(x,2)
    return tuple(a+n*b for a,b in zip(series(x),series(F(2)),strict=True))


@cache
def upper(x):
    l,h = logq(x)
    check(int(l*S)==int(h*S) and x>1,'log grid')
    return F(int(h*S)+1,S)


def constant_check():
    def atan(p,n):
        return sum(F((-1)**j,(2*j+1)*p**(2*j+1)) for j in range(n))
    pi = 16*atan(5,8)-4*atan(239,5)
    gamma = sum(F(1,j) for j in range(1,101))-logq(100)[1]-F(1,200)
    check(gamma+logq(2*pi)[0]>F('2.41508'),'Gamma')
    a = [(F(1,h),F(1,l),w) for l,h,w in PROFILE]
    check(sum((h-l)*w for l,h,w in a)==R,'order mass')
    def term(x,c):
        check(x>=0,'kernel argument')
        return x*c*logq(x)[int(c>0)] if x else F(0)
    total = F(0)
    overlap = {2:0,3:0,4:0}
    for l,h,w in a:
        r = F(w*w,2)
        total += term(h,r)+term(l,-r)+term(h-l,-r)-r*(h-l)*F('2.41508')
        for s,t,v in a:
            r = F(w*v,4)
            if h<=s:
                total += term(t-l,-2*r)+term(s-l,2*r)+term(t-h,2*r)+term(s-h,-2*r)
            total += term(h+t,r)+term(h+s,-r)+term(l+t,-r)+term(l+s,r)
            for q in overlap:
                overlap[q] += w*v*max(0,min(h,F(t,q))-max(l,F(s,q)))
    check(overlap=={2:F(29,36),3:F(2,9),4:F(1,36)},'overlaps')
    total += sum(x*upper(min(q,6-q)) for q,x in overlap.items())
    check(total<2*R*F('-.33454'),'spectral fee')
    check(logq(F(27,2))[1]<2*F('1.302'),'mass bound')
    for n,h in [(12,30),(6,13)]:
        cost = (5 if n==12 else 1)*upper(2)
        check(F(h-cost,n)-F(upper(3),4)-F('.33454')>F('1.302'),'rational mark')


def root(u,v):
    # q=2u/32 and x=(v/32)^2
    a,b = 0,30000
    while b-a>1:
        z = (a+b)//2
        w = 32*z**3-2*u*10**12
        if w>0 and w**3>27*32*v*v*z**3*10**24:
            b = z
        else:
            a = z
    check((32*b**3-2*u*10**12)**3>27*32*v*v*b**3*10**24,'cubic')
    return b


def arch():
    r = F('.381966')
    check((3-2*r)**2>5 and logq(F(1,r))[1]<2*SHIFT,'selection')
    z = F('2.087')
    check(z**3>3*z and (z**3-3*z)**2>8 and z*z<F('4.357'),'common leader')
    check(max(root(33+i,33+i)*root(33+i,32-i) for i in range(32))<435700000,'real cells')
    check(logq(F('4.357'))[1]<4*F('.368'),'arch twelve')
    check(F('.618')**2<r and F('.7256')**3>F('.382') and
          logq(F('1.7256'))[1]<2*F('.2728'),'neither leads')
    check(F('.852')**3>1-r and F(upper(2),3)+F(logq(F('1.852'))[1],2)
          <2*F('.2728'),'one leads')


def integral(c,d,j,milli,high=False):
    w = F(milli,1000)
    result = -w*(F(logq(2)[not high],2)+F(logq(3)[not high] if j else -logq(3)[high],4))
    for a,b,r in PROFILE:
        lines = [(F(w,2),0),(F(-w,2),c)] if r==1 else [(w,0),(F(0),d),(-w,2*c)]
        cuts = {a,b}
        for u,v in lines:
            for x,y in lines:
                if x!=u and a<F(y-v,u-x)<b:
                    cuts.add(F(y-v,u-x))
        cuts = sorted(cuts)
        for l,h in zip(cuts,cuts[1:]):
            u,v = min(lines,key=lambda p:F(p[0]*(h+l),2)+p[1])
            result += u*logq(F(h,l))[int((u<0)!=high)]+v*(F(1,l)-F(1,h))
    return F(result,R)


def margin_indices():
    out = []
    for c,d,j,w,n in TESTS[:14]+[TESTS[15],TESTS[14]]+TESTS[16:]:
        a,b = (10**16*(integral(c,d,j,w,flag)-F(n,S)) for flag in (False,True))
        check(0<int(a)<a<=b<int(a)+1,'strict calibration interval')
        out.append(int(a))
    return out


def rate(k):
    return T-F(DEBT[min(k,8)-5],k*S)


def losses(d,k):
    x = {44:F(77,184),76:F(77,184)}.get(d,F(7,92))
    y = {44:F(45,92),76:F(45,92)}.get(d,F('.241'))
    return (x if k==5 else y, F(7,23) if d%3==0 else F(5,46), F(9,46) if ODD[d]>1 else 0)


def local_check():
    for c,d,j,w,n in TESTS:
        check(integral(c,d,j,w)>F(n,S),('gain',c,j))
    a = [F(row[-1],S) for row in TESTS]
    def pair(i):
        return F(a[i]+a[i+1],4)
    check(pair(0)>T,'increment')
    for k in range(5,9):
        check(pair(2*k-6)>=k*rate(k),'calibration')
    def dy(l,contact=False):
        return F(F(l,2)-F(3,8)-F(int(contact),36),R)
    for l in map(F,('1','1.5','2','2.375','1.875','2.5')):
        check(F(l-1,8)+F(3*l-2,8)==R*dy(l),'dyadic words')
    for l,g in [(F(1,2),F(5,46)),(F(1),F(7,23))]:
        check(F(min(F(1,2),1-l),12)+F(1-3*l,36)-F(l,3)==-R*g,'ternary words')
    check(5*T+F(5,92)-F(1,8)-pair(12)<F(5,46),'X at three')
    check(F(5*T,2)+F(7,46)-F(1,8)-F(a[14],4)<F(7,23),'X ramified three')
    check(2*(5*T-F(1,8)-pair(12))<F(5,46) and 5*T-F(1,4)-F(a[14],2)<F(7,23),'Y at three')
    check(2*T-pair(14)+F(1,24*R)<F(9,46) and 6*T-2*pair(2)<F(9,46),'odd tame')
    check(5*T-F(1,4)-pair(2)<F(7,92) and dy(1,True)==F(7,92),'X unramified two')
    for r,L in [(44,F(3,2)),(76,F(3,2))]:
        u = losses(r,5)[0]
        check(dy(1+L-F(5,8),True)==u and F(5*T,2)+dy(L)-F(1,6)<u,'X low two')
        check(3*T-F(1,4)+F(dy(L),2)+F(L-1,4*R)<u,'X high two')
    check(max(2*(T+F(x-y,S)) for x,y in zip(DEBT,DEBT[1:]+DEBT[-1:]))<F('.241'),'Y unramified two')
    check(6*T-2*pair(14)<F(45,92) and 7*T-2*pair(16)<F(45,92)==dy(2),'Y ramified')
    check(dy(1)<F('.241'),'Y comparisons')


def base(d,k):
    l,m,p = losses(d,k)
    return (F('.368') if k==5 else F('.2728'))-F('.33454')+l*upper(2)+(m+F(1,4))*upper(3)+(p*upper(ODD[d]) if p else 0)


def cap(d,k):
    r = 1 if k==5 else 2
    return F(base(d,k)+r*rate(k)*SHIFT,r*(rate(k)-F(1,12)))


def limits(d,k):
    h = cap(d,k)
    u = int(10**5*h)+1
    b = 1+int(F(h,upper(2)))
    check(h<F(u,10**5)<b*(upper(2)-F(1,S)),'strict rounding')
    return u,b


def gap(d):
    return {37:int(logq(3)[0]*S)}.get(d,int(logq(2)[0]*S))


def reciprocal(d):
    # Last possible order by the decreasing comparison, independent of the joins.
    n = 6
    while (n+1)*gap(d)<=2*S*cap(d,n+1):
        n += 1
    return n,int(max((j-1)*cap(d,j) for j in range(5,n+1)))+1


def verify():
    constant_check()
    arch()
    local_check()
    check(all(x>=y>0 for x,y in zip(DEBT,DEBT[1:])),'debt monotonicity')
    for d in FIELDS:
        check(cap(d,5)>30 and cap(d,5)>cap(d,6),'transition')
        check(base(d,6)>0 and 2*T*SHIFT+base(d,6)>26*(T-F(1,12)),'tail')
        n,C = reciprocal(d)
        print(f'D={d} N={n} C={C}')
        for k in range(5,9):
            h,b = limits(d,k)
            print(f'  k={k} comparison={cap(d,k)} H<{h//100000}.{h%100000:05} M<2^{b}')
