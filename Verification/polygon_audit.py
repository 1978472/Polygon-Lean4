"""Python 3, mpmath and SymPy. No network or files required."""
import sympy as s
import mpmath as m
p,z=s.symbols("p z",positive=True)
x=z**(2/p)
g=s.sqrt(z)*(4-x)**(p/4)
assert s.simplify(z**2*g.diff(z,2)/g-2*((p-2)*x-2*p)/(p*(4-x)**2))==0
print("Closed form for the triangle second derivative: OK")
# Direct numerical differentiation of the branch defined by the longest arc.
m.mp.dps=85
worst=0
count=0
for n in (3,4,6,10):
 for s0 in [m.mpf("0.32"),m.pi/2-m.mpf("1e-6"),m.pi/2,m.pi/2+m.mpf("1e-6"),m.mpf("1.95")]:
  ratios=[m.mpf(i)/sum(range(n,2*n-1)) for i in range(n,2*n-1)]
  th=[m.pi-s0]+[s0*v for v in ratios]
  assert max(th[1:])<m.pi/2
  lengths=[2*m.sin(a) for a in th]
  w=[m.cos(a)*m.sin(a) for a in th]
  W=sum(w)
  for exponent in [1,m.mpf("1.5"),2,3,4]:
   exponent=m.mpf(exponent)
   for mode in (1,2):
    u=[m.sin(i*mode) for i in range(n)]
    def area_power(h):
     L=[a*(1+exponent*h*v)**(1/exponent) for a,v in zip(lengths,u)]
     def other(q):
      return [m.asin(a*m.sin(q)/L[0]) for a in L[1:]]
     q=m.findroot(lambda q:q+sum(other(q))-m.pi,th[0])
     R=L[0]/(2*m.sin(q))
     area=R**2*sum(m.sin(2*a) for a in [q]+other(q))/2
     return area**(exponent/2)
    h=m.mpf("1e-19")
    numerical=(area_power(h)+area_power(-h)-2*area_power(0))/h**2
    def variance(d):
     return sum(a*b*b for a,b in zip(d,u))-sum(a*b for a,b in zip(d,u))**2/sum(d)
    if s0==m.pi/2:
     vt=sum(m.tan(a)*b*b for a,b in zip(th[1:],u[1:]))
    else:
     vt=variance([m.tan(a) for a in th])
    predicted=exponent*W**(exponent/2-1)*(-vt-(exponent-2)*variance(w))
    err=abs(predicted-numerical)/max(1,abs(predicted))
    worst=max(err,worst)
    assert numerical<0 and err<m.mpf("1e-29"),(n,s0,exponent,err)
    count+=1
print("Directional second derivatives:",count,"worst scaled error:",m.nstr(worst,6))
