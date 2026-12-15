#!/usr/bin/env python3
"""Exact checks for the period-nine counterexample. Standard library only."""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

# R = Q[X]/(X^6 - 6X^4 + 9X^2 - 3), with X mapped to rho = 2 cos(pi/18).
# Vectors below are pairs of ordinary bivariate polynomials over R.
def reduce6(a):
    a = list(a)
    while len(a)>6:
        k = a.pop()
        if k:
            a[-2] += 6*k
            a[-4] -= 9*k
            a[-6] += 3*k
    return tuple(a+[0]*(6-len(a)))

class R:
    __slots__ = ('a',)
    def __init__(self, x):
        if isinstance(x,R): self.a=x.a
        elif isinstance(x,(list,tuple)): self.a=reduce6(x)
        else: self.a=(Q(x),0,0,0,0,0)
    def __neg__(self): return R([-x for x in self.a])
    def __add__(self, v):
        if isinstance(v,Poly): return NotImplemented
        return R([x+y for x,y in zip(self.a,R(v).a)])
    __radd__=__add__
    def __sub__(self,v): return self+(-v)
    def __rsub__(self,v): return v+(-self)
    def __mul__(self,v):
        if isinstance(v,Poly): return NotImplemented
        v=R(v)
        if not any(v.a[1:]): return R([x*v.a[0] for x in self.a])
        a=[0]*11
        for i,x in enumerate(self.a):
            if x:
                for j,y in enumerate(v.a):
                    if y: a[i+j]+=x*y
        return R(a)
    __rmul__=__mul__
    def inv(self):
        cols=[(self*R([0]*j+[1])).a for j in range(6)]
        mat=[[Q(c[i]) for c in cols]+[Q(i==0)] for i in range(6)]
        for i in range(6):
            k=next(k for k in range(i,6) if mat[k][i])
            mat[i],mat[k]=mat[k],mat[i]
            mat[i]=[v/mat[i][i] for v in mat[i]]
            for j in range(6):
                if j!=i and mat[j][i]:
                    mat[j]=[x-mat[j][i]*y for x,y in zip(mat[j],mat[i])]
        w=R([row[-1] for row in mat])
        assert self*w==1
        return w
    def __truediv__(self,v): return self*R(v).inv()
    def __rtruediv__(self,v): return self.inv()*v
    def __bool__(self): return any(self.a)
    def __eq__(self,v):
        if isinstance(v,Poly): return NotImplemented
        return self.a==R(v).a
    def __pow__(self,n):
        assert n>=0
        power=R(1)
        for _ in range(n): power=power*self
        return power
    def __repr__(self): return str(self.a)

class Poly:
    __slots__=('d',)
    def __init__(self,x):
        if isinstance(x,Poly): self.d=x.d
        elif isinstance(x,dict): self.d={k:R(v) for k,v in x.items() if v}
        else: self.d={(0,0):R(x)} if x else {}
    def __add__(self,y):
        a=self.d.copy()
        for k,v in Poly(y).d.items(): a[k]=v+a.get(k,0)
        return Poly(a)
    __radd__=__add__
    def __neg__(self): return Poly({k:-v for k,v in self.d.items()})
    def __sub__(self,v): return self+(-v)
    def __rsub__(self,v): return v+(-self)
    def __mul__(self,y):
        d={}
        for (i,j),x in self.d.items():
            for (u,v),coef in Poly(y).d.items():
                k=(i+u,j+v)
                d[k]=x*coef+d.get(k,0)
        return Poly(d)
    __rmul__=__mul__
    def __truediv__(self,k): return self*R(k).inv()
    def __pow__(self,n):
        assert n>=0
        power=Poly(1)
        for _ in range(n): power=power*self
        return power
    def __eq__(self,v): return self.d==Poly(v).d
    def diff(self,n):
        return Poly({(i-(n==0),j-(n==1)):v*(i,j)[n]
                     for (i,j),v in self.d.items() if (i,j)[n]})
    def at(self,x=0,y=0):
        return sum((v*x**i*y**j for (i,j),v in self.d.items()),R(0))

def add(*vs): return tuple(sum(a) for a in zip(*vs))
def scale(k,u): return tuple(k*x for x in u)
def sub(u,v): return add(u,scale(-1,v))
def dot(u,v): return sum(x*y for x,y in zip(u,v))
def J(u): return (-u[1],u[0])
def det(u,v): return dot(J(u),v)
def diff(v,n): return tuple(Poly(x).diff(n) for x in v)
def center(v): return tuple(Poly(x).at() for x in v)

# Isolate rho.  The modulus is strictly increasing on [sqrt(3), 2],
# where the triple-angle identity identifies rho as its unique root.
def modulus(x): return (x**3-3*x)**2-3
lo,hi=Q(7,4),Q(2)
assert lo**2>3 and modulus(lo)<0<modulus(hi)
for _ in range(100):
    mid=(lo+hi)/2
    if modulus(mid)>0: hi=mid
    else: lo=mid
def positive(x):
    lower=sum(k*(lo if k>=0 else hi)**i for i,k in enumerate(R(x).a))
    assert lower>0, R(x)
rho=R([0,1])
assert modulus(rho)==0  # Automatic in the quotient. The bracket selects the real root.
C=[R(1),rho/2]
for i in range(2,37): C.append(rho*C[-1]-C[-2])
def unit(n): return (C[n%36],C[(9-n)%36])
c,b=unit(2)
r=b/c
h=2*b*b/c
k=2*h*c
ell=k*(1-r*r/2)
m=k*(3-r*r)/2
a=k*(5-r*r)/2
radius=1/(2*b)
for value in (c,b,h,k,ell,m,a,1-3*r*r,2*b-h*h/(2*b*a)):
    positive(value)
e=[unit(4*j) for j in range(9)]
w=[J(x) for x in e]
v=[unit(4*j+2) for j in range(9)]
q=[scale(-radius,x) for x in w]
for j in range(9):
    assert dot(v[j],v[j])==1
    assert sub(q[(j+1)%9],q[j])==v[j]
    assert sub(v[j-1],v[j])==scale(-2*b,w[j])
    assert dot(v[j-1],w[j])==-b and dot(v[j],w[j])==b
    for i in range(j):
        positive(1-dot(v[i],v[j])**2)
        positive(dot(w[j],sub(q[i],q[j])))
        positive(dot(w[i],sub(q[j],q[i])))
print("PASS  exact real algebra, nonagon, distinct central directions modulo sign")

# Variables t and z=s-1, so the orbit center is (0,0).
t=Poly({(1,0):1})
z=Poly({(0,1):1})
s=1+z
ks=[k,ell,k,ell,k,k,m,m,k]
p=[None]*9
def parabola(j,u):
    return add(scale(c+h*u*(1-u),e[j]),scale(b*(1-2*u),w[j]))
for start,end,sign,u,correction in (
        (0,4,-1,t,a*t**4/3),
        (5,8,1,z,-a*(4*z**3+z**4)/3)):
    tau=k*r
    for j in range(start,end+1):
        if j>start: tau=(ks[j-1]-ks[j])/r-tau
        d=sign*(-1)**(j-start)*2*r
        p[j]=add(v[j],scale(d*u,J(v[j])),
                 scale(u*u/2,add(scale(-ks[j],v[j]),scale(tau,J(v[j])))))
    assert tau==-k*r
    p[start+1]=add(p[start+1],scale(correction/(2*b),w[start+1]))
    p[start+2]=add(p[start+2],scale(-correction/(2*b),w[start+3]))
assert p[0]==parabola(0,t) and p[8]==parabola(0,s)
assert p[4]==parabola(5,1+t) and p[5]==parabola(5,1-s)
dp=[diff(p[j],int(j>=5)) for j in range(9)]
jumps=[sub(p[j-1],p[j]) for j in range(9)]
for j in range(9):
    var=int(j>=5)
    assert center(p[j])==v[j]
    assert diff(p[j],1-var)==(0,0)
    assert dot(center(dp[j]),v[j])==0
    assert dot(center(dp[j]),center(dp[j]))==4*r*r
    assert dot(center(diff(dp[j],var)),v[j])==-ks[j]
    positive(ks[j])  # The central curvature magnitude is k_j/(4*r^2).
    if j not in (0,5):
        assert dot(jumps[j],e[j])==0
        assert dot(center(jumps[j]),w[j])==-2*b
St=sum(dot(p[j],v[j]) for j in range(5))
Ss=sum(dot(p[j],v[j]) for j in range(5,9))
assert St==5-a*t*t+a*t**4/3
assert Ss==4-a*z*z-a*(4*z**3+z**4)/3
print("PASS  nine positive central curvature magnitudes, seven flat reflection laws, two edge sums")

def curved(j,u,sgn):
    f=1+a*(u**3-3*u+2)/6
    fp=a*(u*u-1)/2
    D=add(scale(sgn*h*(u-1),e[j]),scale(-2*b,w[j]))
    X=add(scale(sgn*fp/h,e[j]),scale(((u-1)*fp-f)/(2*b),w[j]))
    assert dot(D,X)==f and center(X)==q[j]
    assert dot(D,diff(X,1))==0
    assert dot(D,diff(diff(X,1),1))==-a*u
    assert center(diff(X,1))==scale(sgn*a/h,e[j])
    return D,X
D0,A=curved(0,s+t,-1)
D5,B=curved(5,s-t,1)
assert jumps[0]==scale(s-t,D0) and jumps[5]==scale(s+t,D5)
X=q.copy()
X[0]=A
X[5]=B
action=sum(dot(jumps[j],X[j]) for j in range(9))
assert action==9
for n in (0,1):
    assert sum(dot(dp[j],sub(X[(j+1)%9],X[j]))
               for j in (range(5) if n==0 else range(5,9)))==0
# In (x,t) with x=1+z+t, varying x at fixed t differentiates A in z.
# At fixed x, dz/dt=-1, so the two partial derivatives of A cancel and xi stays fixed.
assert diff(A,0)==diff(A,1)
dxi_dx=dot(center(diff(A,1)),e[0])
# At fixed x only p_0(t) varies in mu=p_0(t) dot Q'(xi), and Q'(0)=e_0.
dmu_dt=dot(center(dp[0]),e[0])
assert dxi_dx==-a/h
assert dmu_dt==h
assert dxi_dx*dmu_dt==-a
print("PASS  curved normals, constant action 9, both stationarity sums, central Jacobian -a")

# Independently propagate each chord by rational line intersections.
# If the previous position is Y/D, the next is q_j+e_j*l/Dnew.
# No division by a polynomial is used. Test the last chord by cross multiplication.
for start,end in ((0,4),(5,8)):
    Y,D=X[start],Poly(1)
    for j in range(start+1,end+1):
        prev=dp[j-1]
        L=dot(prev,sub(Y,scale(D,q[j])))
        Dnew=D*dot(prev,e[j])
        positive(Dnew.at()**2)
        Ynew=add(scale(Dnew,q[j]),scale(L,e[j]))
        assert center(Ynew)==scale(Dnew.at(),q[j])
        assert dot(jumps[j],sub(Ynew,scale(Dnew,q[j])))==0
        assert dot(prev,sub(scale(D,Ynew),scale(Dnew,Y)))==0  # By construction.
        Y,D=Ynew,Dnew
    # The terminal point was prescribed independently of these intersections.
    assert dot(dp[end],sub(scale(D,X[(end+1)%9]),Y))==0
print("PASS  both terminal chord equations hold identically after forward intersection")
print("Exact checks complete. Smooth gluing and continuity arguments are analytic.")
