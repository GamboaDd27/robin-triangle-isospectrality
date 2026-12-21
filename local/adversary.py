"""Third, independent audit of the local data. Exact tensor Newton-Cotes via FLINT.
No previous verifier modules are imported. All decisions use integers or fractions.
Run python -m local.adversary from the directory containing the README.
"""
from pathlib import Path
from fractions import Fraction as R
from flint import fmpz_mat as Z
from math import isqrt, lcm
import json

def check(test, reason):
    if not test: raise ArithmeticError(reason)

N=90
D=44
row=range(N+1)
def weights():
    d=lcm(*range(1,N+2))
    mat=Z([[j**i for j in row] for i in row])
    rhs=Z([[d*N**i//(i+1)] for i in row])
    q=mat.solve(rhs)
    v=[R(str(q[i,0]))/d for i in row]
    den=lcm(*(e.denominator for e in v))
    nums=[int(e*den) for e in v]
    for k in row:
        check((k+1)*sum(t*j**k for j,t in enumerate(nums))==den*N**k,'moment')
    return nums,den
W,Q=weights()
# Square nodes (i/N,j/N) map to simplex points (s,t)=(i(N-j)/N²,j/N).
# Every product has degree <=88 in each square variable before weighting by 1-t.
P=Z([[i**k for k in range(D+1)] for i in row])
def evaluate(c):
    # Homogenize all values to denominator N^(2D), including derivatives.
    vals=[]
    for d in (0,1,2):
        data=[[0]*(D+1) for _ in range(D+1)]
        for a,x in enumerate(c):
            for b,z in enumerate(x):
                i,j=a-(d==1),b-(d==2)
                if min(i,j)>=0:data[i][j]=z*(1,a,b)[d]*N**(2*D-2*i-j)
        T=Z(data)*P.transpose()
        vals.append(P*Z([[(N-j)**k*T[k,j] for j in row] for k in range(D+1)]))
    return vals

def gram(arr,den):
    G=Z([sum(t.tolist(),[]) for t in arr])
    H=G*Z([[W[i]*W[j]*(N-j)*G[k,i*(N+1)+j] for i in row for j in row]
           for k in range(len(arr))]).transpose()
    return [[R(int(z),Q**2*N*den**2) for z in line] for line in H.tolist()]

def traces(arr,den):
    out=[]
    # Positive orientation around the simplex. Endpoints of the top edge of the
    # Duffy square coincide and have zero area weight.
    for nodes in [[(i,0) for i in row],[(N,j) for j in row],[(0,N-j) for j in row]]:
        M=[[int(x[i,j]) for i,j in nodes] for x in arr]
        out.append([[R(sum(t*u*v for t,u,v in zip(W,p,q)),Q*den**2) for q in M] for p in M])
    return out

def bracket(q):
    s=1<<175
    v=isqrt(q.numerator*s*s//q.denominator)
    a,b=R(v,s),R(v+1,s)
    check(0<a and a*a<=q<=b*b,'length')
    return a,b

def linear(G,x,y):
    return sum(s*t*G[i][j] for i,s in x.items() for j,t in y.items())

def square(G,x):return linear(G,x,x)

def mode(rec,den,p,idx,side,eps,slopes):
    for key in ('c','fx','fy'):
        values=rec[key]
        check(len(values)==45 and all(len(s)==45-i for i,s in enumerate(values)),'shape')
        check(all(type(c)==int for s in values for c in s),'integer')
    c,cs,ct=evaluate(rec['c'])
    a,as_,at=evaluate(rec['fx'])
    b,bs,bt=evaluate(rec['fy'])
    den*=N**(2*D)
    M=gram([c,cs,ct,a,as_,at,b,bs,bt],den)
    F=traces([c,a,b],den)
    u,v,w=p
    E=R(rec['E'])
    # Physical normals and lengths from the three oriented tangents.
    def segments(u,v):
        for (dx,dy),G in zip(((u,0),(w-u,v),(-w,-v)),F):
            lo,hi=bracket(dx*dx+dy*dy)
            yield G,lo,hi,{1:dy,2:-dx}
    mass=u*v*M[0][0]
    check(R('.999')<=mass<=R('1.001'),'normalization')
    flux=u*v*(square(M,{1:1/u,3:-1})+square(M,{1:-w/(u*v),2:1/v,6:-1})
         +square(M,{0:E,4:1/u,7:-w/(u*v),8:1/v})/4)
    for G,lo,hi,n in segments(u,v):
        flux+=hi*G[0][0]+2*linear(G,n,{0:1})+square(G,n)/lo
    check(0<=flux<eps**2,'flux')
    def rq(u,v):
        # Pull back a fixed trial polynomial to the unit simplex.
        k=((v*v+w*w)*M[1][1]-2*u*w*M[1][2]+u*u*M[2][2])/(u*v)
        z=list(segments(u,v))
        return tuple((k+sum(s[n]*s[0][0][0] for s in z))/(u*v*M[0][0]) for n in (1,2))
    err=max(abs(q-E) for q in rq(u,v))
    check(err<R('1e-12'),'Rayleigh')
    # Independent slope enclosure from centered quotients. The uniform form
    # remainder at step h is <=100*h^2*rho at the fixed center.
    h=R(1,10**12)
    worst=R(0)
    for k,expected in enumerate(slopes):
        du,dv=(h,0) if k==0 else (0,h)
        l0,l1=rq(u-du,v-dv);r0,r1=rq(u+du,v+dv)
        uncertainty=100*h*(E+err)
        worst=max(worst,abs((r0-l1)/(2*h)-expected)+uncertainty,
                   abs((r1-l0)/(2*h)-expected)+uncertainty)
    check(worst<R('0.000001'),'centered quotient')
    print(' %s%d    eta ~ %.9g   |rho-E| bound ~ %.4g   %s'%(
       side,idx+1,float(flux)**0.5,float(err),("slope bound ~ %.4g"%float(worst)) if slopes else "no slope required"),flush=True)
    return E

def run():
    doc=json.loads(Path(__file__).with_name('data.json').read_text())
    check(type(doc["denominator"]) is int and doc["denominator"]>0,"denominator")
    T=[(R('0.2174089230480102'),R(1),R(0)),(R('.2159284375046017'),R('1.0060818614824194'),R('.09'))]
    J=[[-59444378,60347182,5093886],[-104435408,104434216,41241573],[-143729400,140905203,109460391]]
    out=[]
    for j,p in enumerate(T):
        vals=[]
        for i,rec in enumerate(doc['AB'[j]]):
            s=[] if i==3 else ([-R(c,10**6) for c in J[i][1:]] if j else [R(J[i][0],10**6)])
            vals.append(mode(rec,doc['denominator'],p,i,'AB'[j],R('8.1e-6' if i==3 else '4.3e-6'),s))
        check(len(vals)==4,'count')
        out.append(vals)
    check(max(abs(x-y) for x,y in zip(out[0][:3],out[1][:3]))<R('1e-12'),'match')
    check(out[1][3]-out[0][3]-R('3e-5')>R('.048'),'separation')
    print('Exact tensor quadrature and independent slope enclosures passed.')
if __name__=='__main__':run()
