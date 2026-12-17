"""Recompute the spectral budgets, all unit and prime ideal tests, and joins."""
import ast
from functools import cache
from math import gcd
from collections import Counter
from struct import iter_unpack
from concurrent.futures import ThreadPoolExecutor
from os import environ
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import bounds
from bounds import check, FIELDS
from arithmetic import (UNITS,sign,mul,ZERO,add,coprime,depth,euler,height2,inside,norm,orbit,
                        small_join,unit_sieve,primes,iroot)

HERE = Path(__file__).resolve().parent
BITS = 41
EXPECTED = {
    37: [],
    41: [((-37,10),(-27,-10),(64,0)),((-2,5),(-1,0),(3,-5))],
    44: [],
    57: [((-459,108),(-50,11),(509,-119)),((-1,0),(-1,3),(2,-3))],
    73: [],
    76: [((-32,-13),(-32,13),(64,0))]
}


def audit():
    nodes = [node for path in sorted(HERE.rglob('*.py'))
             for node in ast.walk(ast.parse(path.read_text()))]
    return (sum(isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)) for n in nodes),
            sum(isinstance(n,ast.Div) for n in nodes),
            sum(isinstance(n,ast.Call) and getattr(n.func,'id','') in
                ('float','complex','eval','exec') for n in nodes))


def build(tmp):
    path = str(Path(tmp).joinpath('join'))
    run(['g++','-std=c++20','-O3','-march=native','-Wall','-Wextra','-Werror',
         '-ftrapv',str(HERE.joinpath('join.cpp')),'-o',path],check=True)
    return path


def execute(cmd,d,b):
    with TemporaryDirectory() as work:
        path = Path(work).joinpath('anchors')
        out = run([cmd,str(d),'5',str(b),str(path)],capture_output=True,check=True,text=True).stdout
        validate_anchors(d,b,path.read_bytes())
        return out


@cache
def good_content(d,g):
    # Ramified exponents are already determined by the norm. At a
    # split prime p, the p-order of the content is the smaller order.
    if not 1<=g<=1<<BITS:
        return False
    while (r:=gcd(g,d))>1:
        g //= r
    for p in primes(iroot(g,5)):
        if g==1:
            break
        if g%p==0:
            if g%(p**5):
                return False
            while g%p==0:
                g //= p
    return g==1


def validate_anchors(d,b,data):
    seen,hist = set(),Counter()
    cutoff = 1<<b
    u,v = mul(d,UNITS[d],(cutoff,0))
    for a,c in iter_unpack('=qq',data):
        x = a,c
        check(x not in seen,'duplicate anchor')
        seen.add(x)
        check(sign(d,(a-cutoff,c))>=0 and sign(d,(u-a,v-c))>0,'anchor range')
        check(good_content(d,gcd(a,c)),'coordinate content')
        hist[abs(norm(d,x))] += 1
    del seen
    euler(d,b,hist)
    check(not any(hist.values()),'ideal counts by norm')


def read(d,b,output):
    *lines,last = output.splitlines()
    tag,*values = last.split()
    r,k,s,p,n,digest,pairs,hits,raw = map(int,values)
    check(tag=='join' and (r,k,s)==(d,5,b),'identity')
    check((p,n,digest)==euler(d,b),'Euler comparison')
    check(raw==len(lines) and raw<=hits<=pairs,'join counters')
    classes = set()
    for line in lines:
        tag,*coords = line.split()
        check(tag=='hit' and len(coords)==6,'hit format')
        t = tuple(tuple(map(int,coords[j:j+2])) for j in (0,2,4))
        check(ZERO not in t and add(t[0],add(*t[1:]))==ZERO,'sum')
        check(all(coprime(d,t[i],t[i-1]) for i in range(3)),'primitive')
        u = orbit(d,t)
        check(height2(d,t)==height2(d,u),'invariant')
        order = depth(d,u)
        check(order is None or order>=k,'positive ideal orders')
        if inside(d,u,b):
            classes.add(u)
    return last,classes


def report(provider):
    check(audit()==(0,0,0),'AST')
    print('AST=(0,0,0)')
    bounds.verify()
    print('Calibration margin floors at scale 10^16',bounds.margin_indices())
    print('Unit sieve (exponent excluded, norm survivors, accepted orbits)')
    for d in FIELDS:
        n,candidates,e = unit_sieve(d)
        print(d,n,candidates,sorted(e))
        check(e=={t for t in EXPECTED[d] if sum(abs(norm(d,x))==1 for x in t)>=2},'units')
    print('join D k bits prime_ideals ideals norm_sum_mod_2^64 pairs hits primitive_hits')
    for d in FIELDS:
        line,classes = read(d,BITS,provider(d))
        check(classes==small_join(d,10)==set(EXPECTED[d]),('classes',d,classes))
        print(line)
        for t in sorted(classes):
            print(' ',t,'norms',tuple(norm(d,x) for x in t),
                  'M^2',height2(d,t),'order',depth(d,t) or 'infinite')
        start = next(k for k in range(5,9) if bounds.limits(d,k)[1]<=BITS)
        check(start==6,'first coverage')
        print(f'  classes={len(classes)} k0={start} open k=5 above 2^{BITS} below exp(comparison)')
    print('All checks passed.')


if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        binary = build(tmp)
        with ThreadPoolExecutor(max_workers=int(environ.get('JOIN_WORKERS','4'))) as pool:
            jobs = {d:pool.submit(execute,binary,d,BITS) for d in (73,57,41,76,44,37)}
            report(lambda d:jobs[d].result())
