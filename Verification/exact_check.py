"""Exact checks. Run without -O. No external network or data."""
from itertools import combinations_with_replacement as combos
import sympy as sp
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
a,b=sp.symbols('a b')
h=lambda t:t/(3+t*t)
rhs=4*a*b*(a+b)*(a*a*b*b+a*a+a*b+b*b)/((3+a*a)*(3+b*b)*((a+b)**2+3*(1-a*b)**2))
assert sp.cancel(h(a)+h(b)-h((a+b)/(1-a*b))-rhs)==0
print('Exact angle identity OK')
# J=16*area^2 from Heron or Brahmagupta. Perturb sides by relative rates u.
# J'/J = sum of first derivatives of the four linear factors / their values.
def sign(L,p):
    n=len(L)
    # Four factors sum(L)-2*L[i], with the extra perimeter for triangles.
    rows=[[(-v if i==j else v) for j,v in enumerate(L)] for i in range(4)]
    d=[sum(r) for r in rows]
    J=d[0]*d[1]*d[2]*d[3]
    rows=[[v*(J//s) for v in row] for row,s in zip(rows,d)]
    G=[sum(c) for c in zip(*rows)]
    # Matrix of -4 J^2 F''/(p F) on the relative side velocity coordinates.
    H=[[4*sum(r[i]*r[j] for r in rows)+(4*(p-1)*J*G[i] if i==j else 0)-p*G[i]*G[j]
        for j in range(n)] for i in range(n)]
    assert all(sum(r)==0 for r in H)
    # Sylvester criterion after removing the constant direction.
    x,y,z=H[0][:3]
    _,w,t=H[1][:3]
    assert x>0 and x*w>y*y
    if n==4:
        assert (x*w-y*y)*H[2][2]+2*y*z*t-x*t*t-w*z*z>0
for n in (3,4):
    N=0
    for L in combos(range(1,21),n):
        if 2*max(L)>=sum(L):
            continue
        for p in (1,4):
            sign(L,p)
        N+=1
    print(n,'sides:',N,'tuples, both endpoints OK')
