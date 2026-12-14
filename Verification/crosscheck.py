from pathlib import Path
import zipfile, hashlib, math, random
root=Path(__file__).resolve().parents[1]/'Archive'
if root.exists():
    p=root/'Polygon-Ready'
    with zipfile.ZipFile(root/'Polygon-Archive.zip') as f:
        assert f.testzip() is None
        for name in f.namelist(): assert f.read(name)==(p/name).read_bytes()
        print('Archive members identical:',len(f.namelist()))
    for line in (p/'SHA256SUMS.txt').read_text().splitlines():
        h,n=line.split()
        assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h
    print('All original hashes OK')
# Signed area bound by successive mergers, no nonlinear solver
def det(a,b):return (a.conjugate()*b).imag
def energy(a,c):return sum(x*abs(z)**2 for x,z in zip(c,a))
def quad(a):return 2*sum(det(x,y) for i,x in enumerate(a) for y in a[i+1:])
def check(v,c):
    x=v[0];a=c[0]; err=0
    for y,b in zip(v[1:-1],c[1:-1]):
        assert a+b>0
        err+=abs(complex(a,1)*x-complex(b,-1)*y)**2/(a+b)
        x+=y;a=(a*b-1)/(a+b)
    return abs(energy(v,c)-quad(v)-err)/(1+sum(abs(t)*abs(z)**2 for z,t in zip(v,c)))
import cmath
g=random.Random(173);worst=0;count=0
for n in (3,4,5,12,27,64):
 for head in (.37,math.pi/2,2.8):
  for _ in range(30):
    tail=[g.uniform(.5,2) for i in range(n-1)]
    t=[head]+[x*(math.pi-head)/sum(tail) for x in tail]
    c=[math.cos(x)/math.sin(x) for x in t]
    points=[cmath.exp(2j*sum(t[:i])) for i in range(n)]
    v=[b-a for a,b in zip(points,points[1:]+points[:1])]
    assert abs(energy(v,c)-quad(v))<1e-11
    w=[complex(g.random()-.5,g.random()-.5) for i in range(n-1)]
    w.append(-sum(w))
    worst=max(worst,check(w,c),check(v,c));count+=2
assert worst<1e-9
print('Closed chains and cyclic cases',count,'max scaled residual',worst)
import mpmath as m
m.mp.dps=100
for p in map(m.mpf,['4.000000000001','4.0001','4.75','5','6','17.25','100','1000']):
    k=(2*p/(p-2))**(p/2); l=2**p
    def area(z):
        b=z**(1/p);s=1+b/2
        return (s*(s-1)**2*(s-b))**(p/4)
    gap=area((2*k+l)/3)+area((k+2*l)/3)-2*area((k+l)/2)
    assert gap>0
    print('p',p,'gap',m.nstr(gap,10))
