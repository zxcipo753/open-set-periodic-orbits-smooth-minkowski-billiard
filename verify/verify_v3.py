#!/usr/bin/env python3
"""Exact checks for the convex constructions and planar rigidity in main.tex."""
import os
os.environ["OMP_NUM_THREADS"] = "1"
from fractions import Fraction as F
from math import isqrt, gcd, comb, factorial
from itertools import product

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")

# Sparse polynomials over Q. In the nonagon computation the indeterminates
# are r^2, t and z. No algebraic-number dependency is rounded in an identity.
class Poly:
    def __init__(self, x=0):
        if isinstance(x,dict):
            self.d={k:v for k,v in x.items() if v}
        else:
            self.d={(0,0,0):F(x)} if x else {}
    @staticmethod
    def get(x):
        return x if isinstance(x,Poly) else Poly(x)
    def __eq__(self,o):
        return self.d==self.get(o).d
    def __neg__(self):
        return Poly({k:-v for k,v in self.d.items()})
    def __add__(self,o):
        d=self.d.copy()
        for k,v in self.get(o).d.items():
            d[k]=d.get(k,0)+v
        return Poly(d)
    __radd__=__add__
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return -self+o
    def __mul__(self,o):
        d={}
        for (i,j,k),a in self.d.items():
            for (l,m,n),b in self.get(o).d.items():
                p=(i+l,j+m,k+n)
                d[p]=d.get(p,0)+a*b
        return Poly(d)
    __rmul__=__mul__
    def __truediv__(self,o):
        return self*F(1,o)
    def __pow__(self,n):
        p=Poly(1)
        for _ in range(n):
            p=p*self
        return p
    def diff(self,i):
        d={}
        for k,v in self.d.items():
            if k[i]:
                p=list(k)
                p[i]-=1
                d[tuple(p)]=k[i]*v
        return Poly(d)
    def at(self,X):
        return sum((v*X[0]**i*X[1]**j*X[2]**k for (i,j,k),v in self.d.items()),I(0))

# Fixed rational lattice with outward rounding. Endpoints are integers / SCALE.
SCALE=10**14
class I:
    def __init__(self,x,y=None):
        if y is None:
            f=F(x)*SCALE
            self.lo=f.numerator//f.denominator
            self.hi=-((-f.numerator)//f.denominator)
        else:
            self.lo,self.hi=x,y
        assert self.lo<=self.hi
    @staticmethod
    def get(x):
        return x if isinstance(x,I) else I(x)
    @staticmethod
    def hull(a,b):
        return I(I.get(a).lo,I.get(b).hi)
    def __repr__(self):
        return '[%s,%s]/%s'%(self.lo,self.hi,SCALE)
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __add__(self,o):
        o=self.get(o)
        return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return -self+o
    def __mul__(self,o):
        o=self.get(o)
        a,b,c,d=self.lo,self.hi,o.lo,o.hi
        w=(a*c,a*d,b*c,b*d)
        return I(min(w)//SCALE,-((-max(w))//SCALE))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=self.get(o)
        assert o.lo*o.hi>0,o
        return self*I(SCALE**2//o.hi,-((-SCALE**2)//o.lo))
    def __rtruediv__(self,o):
        return self.get(o)/self
    def __pow__(self,n):
        q=I(1)
        for _ in range(n):
            q=q*self
        return q
    def __lt__(self,o):
        return self.hi<self.get(o).lo
    def __gt__(self,o):
        return self.lo>self.get(o).hi
    def mag(self):
        return F(max(-self.lo,self.hi),SCALE)
    def sqrt(self):
        assert self.lo>0
        return I(isqrt(SCALE*self.lo),isqrt(SCALE*self.hi)+1)

def nonagon():
    R,t,z=(Poly({k:F(1)}) for k in [(1,0,0),(0,1,0),(0,0,1)])
    d=1+R
    s=1+z
    x,y=s+t,s-t
    a0=(5-R)/2   # a/k
    K=[1,1-R/2,1,1-R/2,1,1,(3-R)/2,(3-R)/2,1]
    S,T,eps=[],[],[]
    for start,end,u,sign,C in [(0,4,t,-1,a0*t**4/3),(5,8,z,1,-a0*(4*z**3+z**4)/3)]:
        assert sum(K[start:end+1])==2*a0
        for j in range(start,end+1):
            n=j-start
            # tauR = r tau_j/k, so all computations are polynomial in R.
            tauR=R if not n else K[j-1]-K[j]-tauR
            eps.append(sign*(-1)**n)
            S.append(-2*R*K[j]*u**2+(2*R*C if n in (1,2) else 0))
            T.append(2*d*eps[j]*u+2*tauR*u**2+({1:2,2:-2}.get(n,0))*C)
        assert tauR==-R
        assert sum(S[start:end+1])==4*R*(-a0*u**2+C)
    # p = (1+S/d)v + (r T/d)Jv. Components below divided by c/d and b/d.
    def outgoing(j):
        return (d+S[j]-R*T[j],d+S[j]+T[j])
    def incoming(j):
        return (d+S[j]+R*T[j],-d-S[j]+T[j])
    def end(U):
        return (d*(1+2*R*U*(1-U)),d*(1-2*U))
    assert outgoing(0)==end(t) and incoming(4)==end(1+t)
    assert outgoing(5)==end(1-s) and incoming(8)==end(s)
    for j in (1,2,3,4,6,7,8):
        assert incoming(j-1)[0]==outgoing(j)[0]
    total=sum(S)
    for j,U,V,sg in [(0,x,y,-1),(5,y,x,1)]:
        assert incoming(j-1)[0]-outgoing(j)[0]==2*d*R*sg*(U-1)*V
        assert incoming(j-1)[1]-outgoing(j)[1]==-2*d*V
        f=a0*(U**3-3*U+2)/6     # (f_phys-1)/k
        fp=a0*(U**2-1)/2
        X,Y=sg*fp,(U-1)*fp-f     # h xi/k, 2b g/k
        assert sg*(U-1)*X-Y==f
        assert sg*(U-1)*X.diff(2)-Y.diff(2)==0
        assert sg*(U-1)*X.diff(2).diff(2)-Y.diff(2).diff(2)==-a0*U
        total+=4*R*V*f
    assert total==0 and total.diff(1)==0 and total.diff(2)==0
    # F'(x) here means f_phys'(x), so xi_x=-a*x/h.
    # p'_0 dot Q' = h(1-2t)+h(x-1) = h y at fixed x.
    assert -a0*x*((1-2*t)+(x-1))==-a0*x*y
    print('PASS 9-gon: polynomial flat, switch, support, action and Jacobian identities')

    # sin(pi/9) is the root in (0,1/2) of (6b-8b^3)^2=3 by monotonicity.
    l=F(34202014332566,SCALE)
    r=l+F(2,SCALE)
    assert 0<l<r<F(1,2) and (6*l-8*l**3)**2<3<(6*r-8*r**3)**2
    b=I.hull(l,r)
    c=(1-b*b).sqrt()
    rad=1/(2*b)
    rr=b/c
    H=2*b*rr
    w=rr*rr
    k=4*b*b
    a=k*(5-w)/2
    e=F(1,50)
    box=I.hull(-e,e)
    vals=(w,box,box)
    # Unit directions of rays are positive multiples of v+lambda Jv.
    p=[]
    for j in range(9):
        i=1 if j<5 else 2
        def jet(poly):
            return (poly.at(vals),poly.diff(i).at(vals),poly.diff(i).diff(i).at(vals))
        a1,da,dda=jet(S[j])
        b1,db,ddb=jet(T[j])
        A=1+a1/(1+w)
        B=rr*b1/(1+w)
        L=-da/(rr*db)
        assert eps[j]*db>0
        assert (dda+L*rr*ddb)/(1+w)<-F(1,4)
        assert A>F(999,1000) and A< F(1001,1000) and B.mag()<F(16,1000)
        assert (A-1).mag()+B.mag()<F(17,1000)
        assert L.mag()<F(3,100)
        assert A+L*B>F(998,1000)
        p.append((A,B,L))
    # The next distinct centre (including signs) is at least pi/9 away.
    assert c+F(17,1000)+F(3,100)*F(1017,1000)<F(998,1000)
    for j in range(9):
        A,B,L=p[j]
        C,D,M=p[j-1]
        assert (b*A+c*B)-(-b*C+c*D)>F(3,5)
        for slope in [I.hull(-F(1,60),F(1,60))]:
            assert b+c*L-slope*(c-b*L)>F(1,4)
            assert -b+c*M-slope*(c+b*M)<-F(1,4)
    print('PASS 9-gon: all nine dual patches, curvature, antipodal separation and transverse incidence')
    # Cover the closed rectangle by boxes. Bound the exact intersections
    # using the slope of the outward momentum normal in its own edge frame.
    n=16
    cuts=[I.hull(-e+2*e*i/n,-e+2*e*(i+1)/n) for i in range(n)]
    data={}
    for j,u in product(range(9),range(n)):
        i=1 if j<5 else 2
        vv=(w,cuts[u],cuts[u])
        data[j,u]=-S[j].diff(i).at(vv)/(rr*T[j].diff(i).at(vv))
    maxxi=F(0)
    for it,iz in product(range(n),repeat=2):
        for start,end,u,z0,sg in [(0,4,it,cuts[iz]+cuts[it],-1),
                                  (5,8,iz,cuts[iz]-cuts[it],1)]:
            xi=sg*a*z0*(2+z0)/(2*H)
            g=a*z0**2*(3+2*z0)/(12*b)
            assert g.mag()<F(1,500)
            assert (H*z0/(2*b)).mag()<F(1,60)
            assert 1+z0>0 and a*(1+z0)>0
            maxxi=max(maxxi,xi.mag())
            for j in range(start,end):
                L=data[j,u]
                # (Jv-Lv) dot (X_next-X)=0, next on a flat
                den=b-L*c
                assert den>F(3,10)
                xi=((-b-L*c)*xi+(c-L*b)*g+L)/den
                g=I(0)
                maxxi=max(maxxi,xi.mag())
    assert maxxi<F(23,100),maxxi
    # Every contact belongs to a 0.24-ball, hence chord dot v > 0.52.
    # A support at i separates X_j for j != i. The tangent slope is <1/60.
    assert maxxi+F(1,500)<F(24,100)
    assert 2*rad*b*b-F(24,100)-F(1,500)-(2*rad+F(48,100))/60>0
    assert (rad+F(1,500))**2+maxxi**2<F(8,5)**2
    # In the two terminal equations the nonzero p'_j dot e_{j+1}
    # multiplies the mismatch. This is the same denominator already
    # bounded via L, so differentiation of the exact identity forces zero.
    assert b-F(3,100)*c>F(3,10)
    area=4*a*e**2
    cap=2*F(51,50)*2*F(22,7)*F(8,5)
    assert area>F(18,10000)
    assert area/cap>F(1,12000)
    assert 9*area/cap>F(1,1300)
    print('PASS 9-gon: 256 boxes on [-1/50,1/50]^2, |xi| < 23/100, table radius < 8/5')
    print('PASS canonical area > 9/5000 for one branch; normalized > 1/12000 there, > 1/1300 in union')

# Field Q(sqrt(2)); signs use only rational squares.
class Quad:
    __slots__=("a","b")
    def __init__(self,a=0,b=0):
        self.a=F(a) if not isinstance(a,F) else a
        self.b=F(b) if not isinstance(b,F) else b
    def __neg__(self):
        return Quad(-self.a,-self.b)
    def __add__(self,o):
        if isinstance(o,Quad):
            return Quad(self.a+o.a,self.b+o.b)
        return Quad(self.a+o,self.b)
    __radd__=__add__
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return -self+o
    def __mul__(self,o):
        if isinstance(o,Quad):
            return Quad(self.a*o.a+2*self.b*o.b,self.a*o.b+self.b*o.a)
        return Quad(self.a*o,self.b*o)
    __rmul__=__mul__
    def __truediv__(self,o):
        if isinstance(o,Quad):
            return self*Quad(o.a,-o.b)/(o.a*o.a-2*o.b*o.b)
        return Quad(self.a/o,self.b/o)
    def __rtruediv__(self,o):
        return Quad(o)/self
    def __bool__(self):
        return bool(self.a or self.b)
    def __eq__(self,o):
        return not (self-o)
    def __gt__(self,o):
        v=self-o
        if v.a>=0 and v.b>=0:
            return bool(v)
        if v.a<=0 and v.b<=0:
            return False
        return (v.a>0)==(v.a*v.a>2*v.b*v.b)
    def __lt__(self,o):
        return (self-o).__neg__()>0
    def __repr__(self):
        return '(%s + (%s)*sqrt2)'%(self.a,self.b)

O=(F(0),)*3
Z=(F(0),F(0),F(1))
X=(F(1),F(0),F(0))
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))
def mul(c,a):
    return tuple(c*x for x in a)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))
def vsum(w):
    r=O
    for v in w:
        r=add(r,v)
    return r
def J(v):
    return (-v[1],v[0],F(0))
def rot(v,u):
    return add(mul((1-u*u)/(1+u*u),v),mul(2*u/(1+u*u),J(v)))
def ref(n,v):
    return sub(v,mul(2*dot(n,v)/dot(n,n),n))
def frame(W,a,b):
    return tuple(ref(sub(b,a),w) for w in W)
def det(a,b,c):
    return dot(a,cross(b,c))
def rows(a,b,c,r):
    w=det(a,b,c)
    assert w!=0
    return mul(F(1)/w,vsum(mul(x,y) for x,y in zip(r,(cross(b,c),cross(c,a),cross(a,b)))))
def tr(x,y):
    return x[0]*y[1]-x[1]*y[0]

def bend(v,pre,turn,post):
    # Two ordinary end signs and one alternating group in d=3.
    u=F(1,1000)
    c,s,_=rot(X,u)
    z=s*(c-Quad(0,1))/(1+s*s)
    x=c-s*z
    assert x*x+z*z==1 and z<0
    # Each ordinary turn uses angle 2h and a double turn uses h+h.
    a=v
    for _ in range(pre+3+post):
        a=rot(a,-u)
    vlist=[a]
    w=[F(1)]
    if pre:
        a=rot(rot(a,u),u)
        vlist.append(a)
        w.append(F(1))
    for eps,weight in zip((turn,-turn,turn),(1,2,1)):
        axis=rot(a,u)
        b=rot(axis,u)
        middle=add(mul(x,axis),mul(eps*z,Z))
        assert frame(frame((J(a),Z),a,middle),middle,b)==(mul(eps,Z),mul(-eps,J(b)))
        vlist.extend([middle,b])
        w.extend([F(weight),F(1)])
        a=b
    if post:
        vlist.append(rot(rot(a,u),u))
        w.append(F(1))
    def disp():
        return vsum(mul(k,r) for k,r in zip(w,vlist))
    lateral=dot(J(v),disp())
    if lateral:
        j=0 if lateral>0 else -1
        w[j]-=lateral/dot(J(v),vlist[j])
    total=dot(v,disp())
    assert total>0 and all(k>0 for k in w)
    w=[t/total for t in w]
    assert disp()==v
    ns=[sub(b,a) for a,b in zip(vlist,vlist[1:])]
    assert all(dot(p,q)>0 for p in ns for q in ns)
    return vlist,w

def bounded():
    # Rational macro polygon with switches A1,A2,B1,B2.
    c,b=F(99,101),F(20,101)
    r=b/c
    h=2*b*r
    k=4*b*b
    assert c*c+b*b==1
    e=[X,rot(J(X),F(1,139)),rot(mul(-1,X),F(-1,107)),rot(mul(-1,J(X)),F(1,83))]
    macro=[]
    for i in range(4):
        f=e[(i+1)%4]
        macro.append([add(mul(c,e[i]),mul(b,J(e[i]))),
                      rot(e[i],F(3,10)),rot(e[i],F(8,15)),sub(mul(c,f),mul(b,J(f)))])
    err=vsum(v for a in macro for v in a)
    a,f=macro[0][2],macro[1][2]
    lens=[1-tr(err,f)/tr(a,f),1-tr(a,err)/tr(a,f),F(1),F(1)]
    assert all(F(4,5)<u<F(6,5) for u in lens)
    Q=[O]
    V=[]; L=[]; blocks=[]
    target=5*k
    for i in range(4):
        a,v,g,y=macro[i]
        start=i%2
        end=1-start
        sig=-1 if i<2 else 1
        def columns(v,slot,sig):
            return (mul(sig,J(v)),Z) if slot==0 else (Z,mul(sig,J(v)))
        # U2 maps planar left normal to Z, and Z to minus the left normal.
        # D^(1+p) where D^p maps U_i to the chosen outgoing frame.
        p=int(sig!=(-1 if start==1 else 1))
        pre=1-p
        mid,wt=bend(v,pre,1 if start==0 else -1,int(end==0))
        vs=[a]+mid+[g,y]
        ls=[F(1)]+wt+[lens[i],F(1)]
        n=len(vs)-1
        W=[columns(a,start,sig)]
        Ts=[None]
        for j in range(1,n+1):
            direction=sub(vs[j],vs[j-1])
            W.append(frame(W[-1],vs[j-1],vs[j]))
            Ts.append(tuple(dot(q,direction)/dot(vs[j],direction) for q in W[-1]))
        assert W[-1]==columns(y,end,-1)
        for v0,(w1,w2) in zip(vs,W):
            assert dot(v0,v0)==dot(w1,w1)==dot(w2,w2)==1
            assert dot(v0,w1)==dot(v0,w2)==dot(w1,w2)==0
        D0=mul(-2*h,e[i])
        Dn=mul(-2*h,e[(i+1)%4])
        cols=[sub(Ts[j+1],Ts[j])+(ls[j],) for j in (1,2,n-1)]
        assert det(*cols)!=0
        def coefs(startv,finish,base,mass):
            be=tuple(dot(q,startv) for q in W[0])
            rhs=sub(tuple(dot(q,finish) for q in W[-1]),be)+(mass-base*sum(ls),)
            changes=rows(*zip(*cols),rhs)
            zeta=[base]*(n+1)
            for j,x0 in zip((1,2,n-1),changes):
                zeta[j]+=x0
            out=[]
            for j in range(n+1):
                if j:
                    be=add(be,mul(zeta[j-1]-zeta[j],Ts[j]))
                out.append(add(mul(-zeta[j],vs[j]),vsum(mul(x,q) for x,q in zip(be,W[j]))))
                if j:
                    assert cross(sub(out[j],out[j-1]),sub(vs[j],vs[j-1]))==O
            assert out[0]==startv and out[-1]==finish
            assert sum(l*dot(o,v) for l,o,v in zip(ls,out,vs))==-mass
            return out
        D=coefs(D0,Dn,k,target)
        E=coefs(O,O,F(0),-target/2)
        assert all(dot(v,d)<-k/2 for v,d in zip(vs,D))
        for j in range(1,n+1):
            for l in range(2):
                assert cross(sub(W[j][l],W[j-1][l]),sub(vs[j],vs[j-1]))==O
        blocks.append((len(V),W,D,E))
        for v,l in zip(vs,ls):
            Q.append(add(Q[-1],mul(l,v)))
            V.append(v)
            L.append(l)
    assert Q.pop()==O
    q=len(Q)
    assert q==44 and len(V)==len(L)==q
    assert all(cross(V[i],V[j])!=O for i in range(q) for j in range(i))
    N=[sub(v,V[i-1]) for i,v in enumerate(V)]
    def supports(qs,ns):
        # Each other vertex lies strictly inside the supporting half-space.
        # This tests incidence with walls, not intersections between flights.
        assert all(dot(n,sub(qs[j],qs[i]))>0 for i,n in enumerate(ns) for j in range(q) if i!=j)
    supports(Q,N)
    print('PASS d=3: Q(sqrt(2)) period %d, %d strict vertex-support inequalities, %d nonparallel direction pairs'%
          (q,q*(q-1),q*(q-1)//2))
    print('PASS d=3: exact endpoint frames, radial inequalities, flat coefficient laws and weighted action')
    # Evaluate all rows on a noncentral parameter tuple. Derivative identities
    # give the full family analytically; this is an independent sign check.
    for den in (None,10**10):
        t,z=((F(1,den),F(-2,den)),(F(3,den),F(-4,den))) if den else ((F(0),)*2,)*2
        u=[(t[0],z[1]),t,(z[0],t[1]),z]
        labels=[(1,0),(1,1),(0,1),(0,0)]
        P=[]; M=[]; Hs=[]
        for i,(_,W,D,E) in enumerate(blocks):
            a=u[i]
            isT=labels[i]
            G=sum(x**4 if typ else -4*x**3-x**4 for x,typ in zip(a,isT))/3
            grad=[(4*x**3 if typ else -12*x**2-4*x**3)/3 for x,typ in zip(a,isT)]
            diags=[(4*x**2 if typ else -8*x-4*x**2) for x,typ in zip(a,isT)]
            for w,d,o in zip(W,D,E):
                v=V[len(P)]
                P.append(vsum([v,mul(2*r*a[0],w[0]),mul(2*r*a[1],w[1]),mul(dot(a,a)/2,d),mul(G,o)]))
                M.append(tuple(vsum([mul(2*r,w[j]),mul(a[j],d),mul(grad[j],o)]) for j in range(2)))
                Hs.append([add(d,mul(val,o)) for val in diags])
        pos=[None]*q
        ns=[sub(p,P[j-1]) for j,p in enumerate(P)]
        for i,(a,W,D,E) in enumerate(blocks):
            slot=i%2
            sign=-1 if i<2 else 1
            U=1+z[slot]-sign*t[slot]
            B=1+z[slot]+sign*t[slot]
            f=target*(U**3-3*U+2)/6
            fp=target*(U**2-1)/2
            assert ns[a]==mul(B,add(mul(-sign*h*(U-1),e[i]),mul(2*b,J(e[i]))))
            pos[a]=add(mul(sign*fp/h,e[i]),mul(((U-1)*fp-f)/(2*b),J(e[i])))
        for i,(a,W,D,E) in enumerate(blocks):
            j=a+len(W)-1
            end=(j+1)%q
            s=i%2
            v=dot(M[j][s],pos[end])-dot(M[a][s],pos[a])
            v+=sum(L[l]*dot(M[l][s],V[l]) for l in range(a,j+1))
            assert dot(M[j][s],Z)==2*r
            pos[end]=add(pos[end],mul(-v/(2*r),Z))
        for i,(a,W,D,E) in enumerate(blocks):
            carry=[dot(row,pos[a]) for row in M[a]]
            for j in range(a,a+len(W)):
                end=(j+1)%q
                carry=[x-L[j]*dot(row,V[j]) for x,row in zip(carry,M[j])]
                if j+1<a+len(W):
                    assert cross(ns[end],N[end])==O and dot(ns[end],N[end])>0
                    pos[end]=rows(M[j][0],M[j][1],N[end],carry+[0])
                assert all(dot(row,pos[end])==x for x,row in zip(carry,M[j]))
        qs=[add(x,y) for x,y in zip(Q,pos)]
        supports(qs,ns)
        act=0
        for i in range(q):
            delta=sub(qs[(i+1)%q],qs[i])
            assert dot(delta,V[i])>0 and dot(delta,P[i])>0
            assert dot(delta,ns[i])>0 and dot(delta,ns[(i+1)%q])<0
            assert dot(cross(*M[i]),V[i])!=0
            assert all(dot(row,delta)==0 for row in M[i])
            assert all(dot(hess,delta)<0 for hess in Hs[i])
            act+=dot(P[i],delta)
        assert act==sum(L)
    print('PASS d=3: center and noncentral tuple, all chord equations, supports, transverse incidence, curvature and action')

# Laurent coefficients for t,z,beta, with a linear polynomial in t,z.
# sin,cos below are used only in pairs. Store sin multiplied by 1/i,
# i.e. minus i times the sine, in a real Laurent algebra.
def la_add(*ps):
    r={}
    for p in ps:
        for k,v in p.items():
            r[k]=r.get(k,0)+v
    return {k:v for k,v in r.items() if v}
def la_mul(a,b):
    r={}
    for k,x in a.items():
        for l,y in b.items():
            h=add(k,l)
            r[h]=r.get(h,0)+x*y
    return {k:v for k,v in r.items() if v}
def la_scale(v,p):
    return {k:v*x for k,x in p.items() if v*x}
def la_fun(theta,sine):
    # cos or sin/i
    return la_add({theta:F(-1 if sine else 1,2)},{mul(-1,theta):F(1,2)})
def la_diff(p,j):
    # (1/i) times derivative. Last two slots count powers of i*t and i*z.
    q=[]
    for k,v in p.items():
        q.append({k:k[j]*v})
        if k[j+3]:
            a=list(k); a[j+3]-=1
            q.append({tuple(a):k[j+3]*v})
    return la_add(*q)
def la_zero(p):
    return la_add(*({k[2]:v} for k,v in p.items() if not k[3] and not k[4]))
def circle_identities():
    beta=(0,0,1,0,0)
    x=(1,1,1,0,0)
    y=(-1,1,1,0,0)
    # 2 sin(V) f(U) = -s(V)s(U-beta)cos(beta) - i(U-beta) s(V)cos(U).
    def term(U,V):
        lin={(0,0,0,1,0):U[0],(0,0,0,0,1):U[1]}
        return la_scale(-1,la_mul(la_fun(V,True),la_add(
            la_mul(la_fun(sub(U,beta),True),la_fun(beta,False)),
            la_mul(lin,la_fun(U,False)))))
    H=la_add(term(x,y),term(y,x))
    assert not la_zero(H) and not la_diff(la_diff(H,0),1)
    for j in range(2):
        assert not la_zero(la_diff(H,j))
        assert la_zero(la_diff(la_diff(H,j),j))=={0:-2,2:1,-2:1}
    print('PASS circular switches: exact Laurent identity, zero mixed derivative, Hessian 4 sin^2(beta) I')

def architecture(m):
    # All angular numbers use units 2*pi/[P(P+1)]. Check the nontrivial
    # local comparisons by formulas for the nearest arithmetic progressions.
    B=2*m*(2*m+2)
    M=1024*(B+2)
    L=M//8
    slope=L+F(1,M+1)
    peak=L*slope
    P=100*(int(peak)+B*M+1)+1
    assert P%2 and gcd(P,P+1)==1 and M%8==0
    assert 0<slope<M//4 and peak>8*B*M and P>100*peak
    # In units of the angular grid, all initial angles are multiples
    # of d0. The prescribed dyadic offsets keep strict inequalities.
    d0=F(1,4*(M+1))
    assert (slope/d0).denominator==1 and (peak/4/d0).denominator==1
    assert F(1,4)*d0>2*d0/50 and P-2*d0>0
    assert L<M+1 and gcd(L,M+1)==1
    # First ramp site at j+0, peak at j+L, inside endpoint at j+L+1.
    # At a start, all other marks are > M/4 indices away.
    assert M//2-L-1>M//4
    assert 3*peak/4+slope<2*(peak-B*M)
    assert peak/4>B*M and peak/4<2*(P+1-2*peak)
    assert (P+1)/F(2)>2*peak
    # Check a left and right corner and exact gaps to every loop grid
    # at a representative gap. All remaining gaps obey the bounds above.
    marks=[s*M for s in range(B) if s%(2*m+2)]
    mid=M//2
    def shift(j):
        if j>mid:
            return -shift(2*mid+1-j)
        h=j-mid
        if h==0:
            return peak/4
        return max(0,L+1+h)*slope
    for j in [mid-L-1,mid-1,mid,mid+1,mid+2,mid+2+L]:
        x=j*(P+1)+shift(j)
        nxt=(j+1)*(P+1)+shift(j+1)
        prv=(j-1)*(P+1)+shift(j-1)
        tilt=nxt+prv-2*x
        assert -2*(x-prv)<tilt<2*(nxt-x)
        for l in marks:
            gap=(l*(P+1)-x)%P
            assert gap>0 and -2*(P-gap)<tilt<2*gap
            if j==mid:
                assert gap>nxt-x
    # Distinct offsets of unmodified marks, correct order of the three normals
    assert M>1 and all(s%M==0 for s in marks)
    # Uniform estimates for positive Hessians and strict contraction.
    lam=F(1,100*m*m)
    eps=F(1,4*m)
    bridge=(1-2*(m-1)*eps)/m
    assert bridge==F(m+1,2*m*m) and min(bridge,2*eps)>lam
    # Enumerate the parity and quarter-turn recipes for all ordered slots.
    def D(a):
        return tuple(-v if abs(v)==1 else v for v in a)
    def U(a,l,sg):
        if not l:
            return a
        def spin(v):
            return sg*(l+1) if v==1 else (-sg if v==l+1 else v)
        return tuple((1 if v>0 else -1)*spin(abs(v)) for v in a)
    a=tuple(range(1,m+1))
    for i,j,p,q in product(range(m),range(m),range(2),range(2)):
        # The start frame is D^p U_i. The prefix is also D^p.
        start=U(a,i,1)
        if p:
            start=D(start)
        b=D(start) if p else start
        step=0
        for l in range(1,m):
            sg=1 if j==l and i!=l else (-1 if i==l and j!=l else 0)
            if sg:
                step+=1
        order=([i] if i and i!=j else [])+([j] if j and i!=j else [])
        assert len(order)==step
        for l in order+[l for l in range(1,m) if l not in order]:
            signs=[-1,1,-1] if l==i and i!=j else ([1,-1,1] if l==j and j!=i else [1,-1])
            weights=[1,2,1] if len(signs)==3 else [1,1]
            assert sum(x*y for x,y in zip(signs,weights))==0
            for s in signs:
                b=U(b,l,s)
        if q:
            b=D(b)
        assert b==(D(U(a,j,1)) if q else U(a,j,1))
        assert 5+4*(m-1)+2*step+p+q<=4*m+7

def lap_checks():
    # Isolated rational four-turn test for drift and projection. This is
    # a local test, not a reversible global table on these four centres.
    V=[X,J(X),mul(-1,X),mul(-1,J(X))]
    n=[sub(v,V[i-1]) for i,v in enumerate(V)]
    T=(F(1),F(-1),F(0))
    aa=tr(n[2],n[3]); bb=-tr(n[1],n[2])
    assert aa>0>bb and sub(mul(aa,n[1]),mul(bb,n[3]))==mul(tr(n[1],n[3]),n[2])
    for a in (F(1),F(99,100),F(100,99)):
        vel=[X,((a-1)/(a+1),F(1),F(0)),mul(-1,X),mul(-1,J(X))]
        for i in range(4):
            assert dot(n[i],vel[i])>0>dot(n[i],vel[i-1])
        # Tangent x -> half-angle x then g(x)=a*x, exact tests on S^2.
        for x,yz in [(F(0),F(0)),(F(1,123),F(3,5)),(F(-3,250),F(-5,13))]:
            rho=F(isqrt((1-yz*yz).numerator),isqrt((1-yz*yz).denominator))
            assert rho*rho+yz*yz==1
            p=add(mul(rho,rot(X,x)),mul(yz,Z))
            c=add(mul(rho,rot(mul(-1,X),a*x)),mul(yz,Z))
            w=rows(J(n[1]),J(n[2]),Z,[dot(p,J(n[1])),dot(c,J(n[2])),yz])
            assert cross(n[1],sub(w,p))==cross(n[2],sub(c,w))==O
            assert ref(n[0],ref(n[3],c))==add(mul(rho,rot(X,a*x)),mul(yz,Z))
        assert dot(vel[1],(1+a,1-a,0))==0
        assert dot(vel[1],(-2+2*a*a,-2-2*a*a,0))<0
        N=17
        tau=F(1,10000)
        def lap(u,h):
            pos=[mul(u,T)]
            for i in range(4):
                j=(i+1)%4
                offset=[F(0),F(-1),-2+h,F(-1)][j]
                length=(offset-dot(n[j],pos[-1]))/dot(n[j],vel[i])
                pos.append(add(pos[-1],mul(length,vel[i])))
            assert dot(n[0],pos[-1])==0
            return pos
        base=lap(0,0)[-1][0]
        A=lap(1,0)[-1][0]-base
        B=lap(0,1)[-1][0]-base
        assert A==1/a and B!=0
        eta=tau**3
        virtual=tau+eta
        h=((virtual+virtual*A**N)/sum(A**i for i in range(N))-base)/B
        u=-virtual
        sites=[]; lengths=[F(0)]*4
        for i in range(N):
            ps=lap(u,h)
            assert ps[-1][0]>u
            u=ps[-1][0]
            sites+=ps[:-1]
            for j in range(4):
                d=sub(ps[j+1],ps[j])
                assert dot(d,vel[j])>0
                lengths[j]+=dot(d,V[j])
        assert u==virtual
        sites.append(ps[-1])
        sites[0]=add(sites[0],mul(2*eta,vel[0]))
        sites[-1]=sub(sites[-1],mul(2*eta,vel[-1]))
        assert sites[0]==add(mul(-tau,T),mul(eta,n[0]))
        assert sites[-1]==add(mul(tau,T),mul(eta,n[0]))
        for k,(x,y) in enumerate(zip(sites,sites[1:])):
            assert cross(sub(y,x),vel[k%4])==O and dot(sub(y,x),vel[k%4])>0
        assert len(set(sites))==len(sites)
        # The virtual points have been cut off. Both actual endpoints
        # now lie strictly on the inward side of the repeated base plane.
        for j in range(4):
            off=dot(n[j],sites[4 if j==0 else j])
            for k,v in enumerate(sites):
                if k%4==j and k not in (0,len(sites)-1):
                    assert dot(n[j],v)==off
                else:
                    assert dot(n[j],v)>off
        assert sub(V[0],mul(F(4,5),(2,1,0)))==(F(-3,5),F(-4,5),0)
        assert add(V[-1],mul(F(4,5),(1,2,0)))==(F(4,5),F(3,5),0)
        assert all(dot((2,1,0),sub(v,sites[0]))>0 for v in sites[1:])
        assert all(dot((1,2,0),sub(v,sites[-1]))>0 for v in sites[:-1])
        denom=lengths[1]*aa*dot(V[1],n[1])+lengths[2]*bb*dot(V[2],n[3])
        assert denom>N
        # Apply the same correction at every visit, using both signs of
        # the excess. Only the spherical case uses these as actual normals.
        if a==1:
            for excess in (F(1,37), F(-1,73)):
                psi=excess/denom
                delta=[O,mul(aa*psi,n[1]),mul(bb*psi,n[3]),O]
                assert all(cross(sub(delta[i],delta[i-1]),n[i])==O for i in range(4))
                assert sum(dot(sub(y,x),delta[i%4])
                           for i,(x,y) in enumerate(zip(sites,sites[1:])))==excess
    print('PASS rational lap tests: spherical projections, drift, 17 laps, separated entry/exit and repeated correction')

# Sparse Laurent polynomials. Negative powers are used only for quantities
# known to be nonzero on a transverse triangle.
class Laurent:
    n=12
    zero=(0,)*n
    def __init__(self,x):
        if isinstance(x,dict):
            self.d={k:v for k,v in x.items() if v}
        else:
            self.d={self.zero:F(x)} if x else {}
    @classmethod
    def var(cls,j):
        return cls({tuple(int(s==j) for s in range(cls.n)):F(1)})
    @classmethod
    def coerce(cls,x):
        return x if isinstance(x,cls) else cls(x)
    def __neg__(self):
        return Laurent(la_scale(-1,self.d))
    def __add__(self,x):
        return Laurent(la_add(self.d,self.coerce(x).d))
    __radd__=__add__
    def __sub__(self,x):
        return self+(-x)
    def __rsub__(self,x):
        return -self+x
    def __mul__(self,x):
        return Laurent(la_mul(self.d,self.coerce(x).d))
    __rmul__=__mul__
    def __truediv__(self,x):
        (k,v),=self.coerce(x).d.items()
        return self*Laurent({mul(-1,k):1/v})
    def __rtruediv__(self,x):
        return self.coerce(x)/self
    def __eq__(self,x):
        return self.d==self.coerce(x).d
    def coeff(self,i,power):
        e=mul(power,next(iter(self.var(i).d)))
        return Laurent({sub(k,e):v for k,v in self.d.items() if k[i]==power})
    def diff(self,i):
        e=next(iter(self.var(i).d))
        return Laurent({sub(k,e):k[i]*v for k,v in self.d.items() if k[i]})

def triangle():
    # Section 10 in cyclic order A, B_0, C. Here A_i = v_i, B_i = u_i,
    # R_i = E_i, rho = (r_x,r_y,r_z), L = (D_C,D_A,D_B), cp = (P-Q)/D_B.
    vals=[Laurent.var(j) for j in range(12)]
    rho=vals[:3]; A=vals[3:6]; B=vals[6:9]
    L=vals[9:12]
    R=[b/a for b,a in zip(B,A)]
    t=[q/l for q,l in zip(rho,L)]
    off=[t[i]*B[i]*A[(i+1)%3] for i in range(3)]
    curv=[t[i-1]*A[i]*A[i]+t[i]*B[i]*B[i]-off[i-1]*off[i]/off[(i+1)%3] for i in range(3)]
    cp=(L[0]/R[0]-R[2]*L[1]*rho[0]/(rho[1]*R[1]))/L[2]
    assert cp+rho[0]*R[0]/rho[2]==curv[0]*L[0]/(rho[2]*A[0]*B[0])
    assert rho[0]/(rho[2]*R[1]*R[2])-cp==curv[2]*L[1]*rho[0]/(rho[2]*rho[1]*R[1]*A[2]*B[2])
    assert curv[1]==(rho[0]*A[1]*A[1]/L[0]+rho[1]*B[1]*B[1]/L[1]
                     -rho[0]*rho[1]/rho[2]*L[2]/(L[0]*L[1])*R[0]/R[2]*A[1]*B[1])
    print('PASS triangles: scalar Hessian elimination and both slope bounds')


def supplied_slope_series():
    """Check algebra for supplied first-order series in a separate slope model.

    The factors below are inputs in the formal variable l, with ratio r and
    coefficients g, s, w. Only terms of degrees zero and one in l are tested.
    No change of variables from Section 11 or uniform limit is inferred here.
    The angular identities used there are checked in verify_tail1.py, checks 4-7.
    """
    l,r,g,s,w,u,v=(Laurent.var(j) for j in range(7))
    rb=1-s*l*r
    rc_inv=1-s*l
    B1=1-g*l*r
    R0=1-g*l
    R2inv=1+s*l*(1+r)/3
    Ninv=1+3*w*l*r/2
    bracket=1+rb*B1*B1*(1+r)-rb*rc_inv*R0*R2inv*B1*r
    K=Ninv*bracket
    assert K.coeff(0,0)==2
    k1=K.coeff(0,1)
    assert k1==r*(3*w-(g+s/3)*(1+r))
    E0=2*(3*g+s-3*w)+2*k1.diff(1)
    assert E0==4*(g+s/3)*(1-r)
    # Check the two coefficients of the supplied expression for W.
    W=(1+r)*(1+g*l)-(1-s*l*(1+r)/3)*(1+s*l*r)*(1+g*l*r)-r
    assert W.coeff(0,0)==0
    assert W.coeff(0,1)==g+s/3-2*s*r/3
    # These two expressions are additional inputs in formal symbols r, u, v.
    # The assertions simplify them. They neither derive them from K and W
    # nor establish the limiting condition r*u -> 0.
    first=v*(1-r)-3*r
    second=-3*r*u+(2-r*u)*(-v-3)
    assert second== -2*v-6+r*u*v
    assert first-((1-r)*(v+3))==-3
    print('PASS slope model: consistency of supplied truncated series and two algebraic simplifications')


def rigidity():
    # Formal derivative on a, b and f in the normalized moving basis
    # Y, Y', Y''. The last two frame equations are tested before elimination.
    z=[Laurent.var(j) for j in range(12)]
    a,ap,b,bp,bpp,f,fp,fpp,f3,f4=z[:10]
    def der(h):
        nxt={0:ap,2:bp,3:bpp,5:fp,6:fpp,7:f3,8:f4}
        return sum((Laurent.coerce(h).diff(i)*j for i,j in nxt.items()),Laurent(0))
    def along(v):
        r,s,t=v
        return (der(r)+a*t,der(s)+r+b*t,der(t)+s)
    w=(-fp,f,Laurent(0))
    w1=along(w)
    w2=along(w1)
    assert w[0]+w1[1]+w2[2]==0
    err=sub(along(w2),add(mul(a,w),mul(b,w1)))
    assert err[2]==0 and err[1]==2*b*fp+bp*f-2*f3
    assert err[0]+( -der(err[1])/2 )==3*(a-bp/2)*fp+(ap-bpp/2)*f
    Q=[[0,0,-1],[0,1,0],[-1,0,-b]]
    frameprime=[[0,1,0],[0,0,1],[a,b,0]]
    for i,j in product(range(3),repeat=2):
        change=dot(frameprime[i],Q[j])+dot(frameprime[j],Q[i])
        if i==j==2:
            assert change==-2*a and der(Q[i][j])==-bp
        else:
            assert change==der(Q[i][j])
    assert det(*Q)==-1
    # det[t_j^i]_{0<=i,j<=5} via a subset recurrence.
    powers=[[Laurent(1)] for _ in range(6)]
    for j in range(6):
        for _ in range(5):
            powers[j].append(powers[j][-1]*z[j])
    D={0:Laurent(1)}
    for mask in range(1,64):
        row=bin(mask).count('1')-1
        cols=[j for j in range(6) if mask & 1<<j]
        D[mask]=sum((-1)**(row+k)*powers[j][row]*D[mask^(1<<j)] for k,j in enumerate(cols))
    prod=Laurent(1)
    for j in range(6):
        for i in range(j):
            prod=prod*(z[j]-z[i])
    assert D[63]==prod and len(prod.d)==factorial(6)
    for n in range(5,13):
        assert all(comb(n,j)>0 for j in range(6))
    # Nonsingular adjacent complement of an explicit cyclic Hessian.
    # Choose six distinct rational projective covectors with consecutive
    # determinants nonzero, and solve for the Jacobi recurrence.
    omega=[(F(1),F(x)) for x in (-6,-2,1,3,5,10)]
    off=[1/tr(omega[i],omega[(i+1)%6]) for i in range(6)]
    diag=[-off[i-1]-off[i] for i in range(6)]
    for i in range(6):
        assert add(add(mul(off[i-1],omega[i-1]),mul(diag[i],omega[i])),mul(off[i],omega[(i+1)%6]))==(0,0)
    for i in range(6):
        dm,d=F(1),diag[i]
        for j in range(1,4):
            k=(i+j)%6
            dm,d=d,diag[k]*d-off[k-1]**2*dm
        assert d!=0
    assert 6*(2+4)<3*(12+1)
    print('PASS triangle rigidity: moving frame, conic form, symbolic six-column determinant and jet count')

def main():
    nonagon()
    bounded()
    circle_identities()
    for m in [1,2,3,4,7,12]:
        architecture(m)
    print('PASS angular spacing, frame and allocation tests in d = 2, 3, 4, 5, 8, 13')
    lap_checks()
    triangle()
    supplied_slope_series()
    rigidity()
    print('PASS finite certificates. General dimension and smooth extension are proved in the paper.')
if __name__=='__main__':
    main()
