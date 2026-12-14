"""Run with Python 3 and SymPy. Symbolic identities and a reproducible numerical check."""
import math as m
import random
import sympy as s

x=s.symbols('x',positive=True)
h=s.tan(x)/(3+s.tan(x)**2)
assert s.simplify(s.diff(h,x,2)+16*s.tan(x)**3*(1+s.tan(x)**2)/(3+s.tan(x)**2)**3)==0
P,b,S=s.symbols('P b S')
assert s.factor((S-b)*(P-2*S)+2*S**2-(S*(P+2*b)-P*b))==0
t,u,r,p=s.symbols('t u r p')
w=t/(1+t*t)
assert s.factor(w*(r*u-t*t*(u-r)*u-(p-1)*u*u)-(t*r*u-(t+(p-2)*w)*u*u))==0
print("3 symbolic checks passed")
def tri(z,p):
    return (z**(1/p)*m.sqrt(4-z**(2/p))/4)**(p/2)
assert 2*tri(62,6)<tri(61,6)+tri(63,6)
print("2F(62), F(61)+F(63):",2*tri(62,6),tri(61,6)+tri(63,6))
rng=random.Random(5153591)
def area(L):
    a=sorted(L)
    def angles(k):
        return [m.asin(k*(v/a[-1])) for v in a]
    outer=sum(angles(1)[:-1])<m.pi/2
    lo,hi=0.,1.
    for _ in range(60):
        k=(lo+hi)/2
        q=angles(k)
        more=(sum(q[:-1])>q[-1]) if outer else (sum(q)<m.pi)
        if more: lo=k
        else: hi=k
    q=angles(hi)
    if outer: q[-1]=m.pi-q[-1]
    return (a[-1]/(2*hi))**2*sum(m.sin(v)*m.cos(v) for v in q)
def lengths(n,outer):
    if outer:
        v=[rng.uniform(.2,1) for _ in range(n-1)]
        q=[x*rng.uniform(.6,1.2)/sum(v) for x in v]
        q.append(m.pi-sum(q))
    else:
        v=[rng.uniform(.9,1.1) for _ in range(n)]
        q=[m.pi*x/sum(v) for x in v]
    rng.shuffle(q)
    return [2*m.sin(x) for x in q]
N=0
for n in range(3,13):
    for p in [1,1.5,2,3,4]:
        for j in range(40):
            a,b=lengths(n,j%2),lengths(n,(j//2)%2)
            c=[(x**p+y**p)**(1/p) for x,y in zip(a,b)]
            assert area(c)**(p/2)+1e-8>=area(a)**(p/2)+area(b)**(p/2)
            N+=1
print("Direct area comparisons passed:",N)
