#!/usr/bin/env python3
"""Rational three-dimensional realization of the connector construction.

The four switches and all auxiliary reflection normals are reproducible.
No optimization, floating point arithmetic, or external packages are used.
"""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

def plus(*args): return tuple(sum(a,F(0)) for a in zip(*args))
def mul(k,u): return tuple(k*x for x in u)
def neg(u): return mul(-1,u)
def minus(u,v): return plus(u,neg(v))
def dot(u,v): return sum((x*y for x,y in zip(u,v)),F(0))
def cross(u,v):
    a,b,c=u
    x,y,z=v
    return b*z-c*y,c*x-a*z,a*y-b*x
def combination(vs,cs): return plus(*(mul(k,v) for k,v in zip(cs,vs)))
def basis(n,i): return tuple(F(j==i) for j in range(n))
def reflection(x,n): return minus(x,mul(2*dot(x,n)/dot(n,n),n))
def reflect_frame(f,n): return tuple(reflection(x,n) for x in f)
def orient(f): return dot(f[0],cross(f[1],f[2]))
def ortho(f):
    assert len(f)==3 and abs(orient(f))==1
    assert all(dot(x,y)==int(i==j) for i,x in enumerate(f) for j,y in enumerate(f))
def solve(columns,rhs):
    n=len(rhs)
    rows=[[F(x) for x in row] for row in zip(*columns,rhs)]
    assert len(columns)==n==len(rows)
    for j in range(n):
        i=next(k for k in range(j,n) if rows[k][j])
        rows[i],rows[j]=rows[j],rows[i]
        rows[j]=[x/rows[j][j] for x in rows[j]]
        for i in range(n):
            if i!=j:
                rows[i]=[x-rows[i][j]*y for x,y in zip(rows[i],rows[j])]
    ans=tuple(row[n] for row in rows)
    assert combination(columns,ans)==rhs
    return ans

zero=(F(0),)*3
axis=tuple(basis(3,i) for i in range(3))
# Householder frames with integer defining vectors.
def fixed_frame(i):
    n=(F(i+1),F(2*i+5),F(i*i+7))
    f=reflect_frame(axis,n)
    ortho(f)
    return f

def switch(i):
    a,b,w=fixed_frame(i+1)
    h=i%2
    incoming=[a,w,w]
    outgoing=[b,w,w]
    incoming[h+1]=neg(b)
    outgoing[h+1]=a if i<2 else neg(a)
    ortho(incoming)
    ortho(outgoing)
    return tuple(incoming),tuple(outgoing),w
sw=[switch(i) for i in range(4)]
# Prescribe four noncoplanar switches.  All other vertices are reconstructed.
anchors=[zero,(F(1,100),F(0),F(0)),(F(1,100),F(1,100),F(1,500)),
         (F(0),F(1,100),-F(3,1000))]

def block_frames(i):
    start=sw[i][1]
    target=sw[(i+1)%4][0]
    fs=[start]
    def turn(v):
        n=minus(v,fs[-1][0])
        g=reflect_frame(fs[-1],n)
        assert g[0]==v
        ortho(g)
        fs.append(g)
    # A rational tetrahedron with barycentric coordinates 1,2,2,3 over 8.
    f=fixed_frame(10+i)
    for v in f: turn(v)
    turn(combination(f,(-F(1,3),-F(2,3),-F(2,3))))
    close=[]
    q=F(1,500)
    for l in (1,2):
        turn(fixed_frame(20+3*i+l)[l])
        close.append(len(fs)-1)
        turn(plus(mul((1-q*q)/(1+q*q),fs[-1][0]),
                  mul(2*q/(1+q*q),fs[-1][l])))
    turn(fixed_frame(40+i)[1])
    if orient(fs[-1])!=orient(target):
        turn(fixed_frame(50+i)[2])
    # Match the last two columns by two reflections. Parity matches the first.
    for l in (1,2):
        n=minus(target[l],fs[-1][l])
        fs.append(reflect_frame(fs[-1],n))
        ortho(fs[-1])
    assert fs[-1]==target
    return fs,close+[2]

def lengths(i,fs):
    disp=minus(anchors[(i+1)%4],anchors[i])
    ls=[F(j+1,10000) for j in range(len(fs))]
    others=[j for j in range(len(fs)) if j not in (1,2,3,4)]
    rhs=disp+(F(1),)
    for j in others: rhs=minus(rhs,mul(ls[j],fs[j][0]+(F(1),)))
    ls[1:5]=solve([fr[0]+(F(1),) for fr in fs[1:5]],rhs)
    assert min(ls)>0 and sum(ls)==1 and ls[2]>F(1,8)
    return ls

def end_acc(i):
    return mul(-2,plus(sw[i][0][0],sw[i][1][0]))

def coefficient_sequence(fs,indices,ls,start,stop,radial):
    vs=[f[0] for f in fs]
    ns=[minus(vs[j],vs[j-1]) for j in range(len(vs))]
    T=[None]+[tuple(dot(w,ns[j])/dot(vs[j],ns[j]) for w in fs[j][1:])
              for j in range(1,len(vs))]
    for l,j in enumerate(indices[:2]): assert T[j+1]==mul(-500,basis(2,l))
    cols=[minus(T[j+1],T[j])+(ls[j],) for j in indices]
    base=-dot(start,vs[0])
    assert base==-dot(stop,vs[-1])
    beta=tuple(dot(w,start) for w in fs[0][1:])
    terminal=tuple(dot(w,stop) for w in fs[-1][1:])
    corrections=solve(cols,minus(terminal,beta)+(radial-base,))
    ks=[base]*len(fs)
    for j,b in zip(indices,corrections): ks[j]+=b
    if radial==2: assert min(ks)>0
    ds=[]
    for j,f in enumerate(fs):
        if j: beta=plus(beta,mul(ks[j-1]-ks[j],T[j]))
        ds.append(combination(f,(-ks[j],)+beta))
        if j: assert cross(minus(ds[j],ds[j-1]),ns[j])==zero
    assert ds[0]==start and ds[-1]==stop
    assert sum(l*dot(v,d) for l,v,d in zip(ls,vs,ds))==-radial
    return ds

frames=[]; Q=[]; blocks=[]; Ds=[]; Es=[]; L=[]; first={}
for i in range(4):
    fs,ix=block_frames(i)
    ls=lengths(i,fs)
    ds=coefficient_sequence(fs,ix,ls,end_acc(i),end_acc((i+1)%4),F(2))
    es=coefficient_sequence(fs,ix,ls,zero,zero,F(-1))
    first[len(frames)]=i
    q=anchors[i]
    for j,f in enumerate(fs):
        frames.append(f); Q.append(q); blocks.append(i); L.append(ls[j])
        Ds.append(ds[j]); Es.append(es[j])
        q=plus(q,mul(ls[j],f[0]))
    assert q==anchors[(i+1)%4]
N=len(frames)
assert N == 50
V=[f[0] for f in frames]
assert len(set(Q))==N
for i,j in combinations(range(N),2): assert cross(V[i],V[j])!=zero
for i,q in enumerate(Q):
    assert minus(Q[(i+1)%N],q)==mul(L[i],V[i])
    for j,v in enumerate(V):
        if i!=j and i!=(j+1)%N: assert cross(minus(q,Q[j]),v)!=zero
    assert dot(Ds[i],V[i])<0
    if i not in first:
        n=minus(V[i],V[i-1])
        assert reflect_frame(frames[i-1],n)==frames[i]
        for arr in (Ds,Es): assert cross(minus(arr[i],arr[i-1]),n)==zero
print("PASS  d=3 rational witness,",N,"flights, all flat coefficient laws, signs and nonincidences")

# Rank certificate over a prime field (a nonzero minor also works over Q).
prime=1000000007
assert all(prime%j for j in range(2,31624))
def mod(x): return x.numerator*pow(x.denominator,-1,prime)%prime
columns=[]
for j in range(N):
    if j in first:
        free=[sw[first[j]][2]]
    else:
        n=minus(V[j],V[j-1])
        k=next(k for k in range(3) if n[k])
        free=[minus(axis[l],mul(n[l]/n[k],axis[k])) for l in range(3) if l!=k]
    for q in free:
        row=[0]*(2*N)
        for a in range(2):
            row[2*j+a]=mod(-2*dot(frames[j][a+1],q))
            row[2*((j-1)%N)+a]=mod(2*dot(frames[j-1][a+1],q))
        columns.append(row)
pivots={}
for row in columns:
    for j in range(2*N):
        if not row[j]: continue
        if j in pivots:
            row=[(x-row[j]*y)%prime for x,y in zip(row,pivots[j])]
        else:
            inv=pow(row[j],-1,prime)
            pivots[j]=[inv*x%prime for x in row]
            break
assert len(pivots)==len(columns)==2*N-4
print("PASS  exact free-position rank",len(pivots),"of",2*N,"scalar chord equations")

# Four independently variable parameters, ordered t_1, t_2, z_1, z_2.
active=((0,3),(0,1),(2,1),(2,3))
def specialize(par):
    P=[]; DP=[]; DD=[]
    for j,fr in enumerate(frames):
        labels=active[blocks[j]]
        us=[par[l] for l in labels]
        G=F(0); GP=[]; GPP=[]
        for l,u in zip(labels,us):
            if l<2:
                G+=u**4/3; GP.append(4*u**3/3); GPP.append(4*u**2)
            else:
                G-=(4*u**3+u**4)/3
                GP.append(-4*u**2-4*u**3/3); GPP.append(-8*u-4*u**2)
        P.append(plus(fr[0],mul(2,combination(fr[1:],us)),
                      mul(dot(us,us)/2,Ds[j]),mul(G,Es[j])))
        DP.append([plus(mul(2,fr[l+1]),mul(us[l],Ds[j]),mul(GP[l],Es[j])) for l in (0,1)])
        DD.append([plus(Ds[j],mul(gpp,Es[j])) for gpp in GPP])
    # Each prescribed switch is a line O_i + w_i zeta_i. The one scalar
    # coordinate zeta_i is solved below, then all flat points are propagated.
    offsets=[]; centers=[]
    for idx,i in first.items():
        a,b=V[idx-1],V[idx]
        t,z=par[i%2],par[i%2+2]
        sg=F(-1 if i<2 else 1)
        U=1+z-sg*t
        W=1+z+sg*t
        f=(U**3-3*U+2)/3
        fp=U**2-1
        n=plus(minus(a,b),mul(sg*(U-1),plus(a,b)))
        assert minus(P[idx-1],P[idx])==mul(W,n)
        off=plus(mul((f-(U-1)*fp)/2,minus(a,b)),mul(sg*fp/2,plus(a,b)))
        assert dot(n,off)==f
        offsets.append(off); centers.append(idx)
    # On a block the telescoping sum of DP^T delta X across all flats
    # leaves just the two endpoints plus sum L_j DP_j^T v_j.
    zetas=[None]*4
    for i,j in enumerate(centers):
        stop=centers[i+1] if i<3 else N
        nxt=(i+1)%4
        for l in (0,1):
            total=sum(L[k]*dot(DP[k][l],V[k]) for k in range(j,stop))
            total+=dot(DP[stop-1][l],offsets[nxt])-dot(DP[j][l],offsets[i])
            a=-dot(DP[j][l],sw[i][2])
            b=dot(DP[stop-1][l],sw[nxt][2])
            assert (a,b) in ((-2,0),(0,2))
            label=i if a else nxt
            val=-total/(a+b)
            assert zetas[label] in (None,val)
            zetas[label]=val
    X=[None]*N
    for j,i in first.items(): X[j]=plus(Q[j],offsets[i],mul(zetas[i],sw[i][2]))
    for j in range(N):
        nxt=(j+1)%N
        if nxt not in first:
            norm=minus(V[nxt],V[j])
            ray=cross(*DP[j])
            step=dot(norm,minus(Q[nxt],X[j]))/dot(norm,ray)
            X[nxt]=plus(X[j],mul(step,ray))
            assert dot(norm,minus(X[nxt],Q[nxt]))==0
    action=F(0)
    for j in range(N):
        x=minus(X[(j+1)%N],X[j])
        assert cross(*DP[j]) != zero
        for i, point in enumerate(X):
            if i not in (j, (j + 1) % N):
                assert cross(minus(point, X[j]), x) != zero
        assert all(dot(u,x)==0 for u in DP[j])
        assert dot(x,V[j])>0 and dot(x,P[j])>0
        assert all(dot(u,x)<0 for u in DD[j])
        assert dot(x,minus(P[j-1],P[j]))<0
        assert dot(x,minus(P[j],P[(j+1)%N]))>0
        action+=dot(x,P[j])
    assert action==4
    if not any(par): assert X==Q

specialize((F(0),)*4)
specialize(tuple(F(i,10**12) for i in (1,-2,3,-4)))
print("PASS  d=3 center and noncentral rational propagation, last chords, transversality and action 4")
