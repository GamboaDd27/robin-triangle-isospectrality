"""Rational residual, geometry and slope checks for the two center triangles."""
import json,math
from pathlib import Path
from flint import fmpq as Q, fmpq_mpoly_ctx
from fractions import Fraction
def need(e):
    if not e: raise ArithmeticError('local proof condition failed')
def dec(t):
    q=Fraction(str(t))
    return Q(q.numerator,q.denominator)
def approx(v):return int(v.numerator)/int(v.denominator)
def norm_bounds(q):
    k=10**32
    a=math.isqrt(int(q.numerator)*k*k//int(q.denominator))
    t,T=Q(a,k),Q(a+1,k)
    need(0<t and t*t<=q<=T*T)
    return t,T

A=(dec('.2174089230480102'),Q(1),Q(0))
B=(dec('.2159284375046017'),dec('1.0060818614824194'),dec('.09'))
ctx=fmpq_mpoly_ctx.get(('u','v'))
X,Y=ctx.gens()
Z=ctx.constant(0)
def mode(t,rec,den):
    u,v,w=t
    E=dec(rec['E'])
    def poly(key):
        a=rec[key]
        return ctx.from_dict({(i,j):Q(c,den) for i,row in enumerate(a) for j,c in enumerate(row)})
    def dx(p):return p.derivative(0)/u
    def dy(p):return (p.derivative(1)-w*dx(p))/v
    def area(p):
        f=p.integral(1)
        r=(f.compose(X,1-X)-f.compose(X,Z)).integral(0)
        return u*v*(r(1,0)-r(0,0))
    p,h,k=map(poly,('c','fx','fy'))
    x,y=dx(p),dy(p)
    m=area(p*p)
    err=area((x-h)**2+(y-k)**2+(dx(h)+dy(k)+E*p)**2/4)
    xx,xy,yy=area(x*x),area(x*y),area(y*y)
    q0=q1=xx+yy
    g0=g1=-2*(xx-w/v*xy)/u
    j0=j1=-2*yy/v
    for U,V,a,b in [(X,Z,0,-u),(Z,X,-v,w),(1-X,X,v,u-w)]:
        lo,hi=norm_bounds(a*a+b*b)
        n=a*h+b*k
        def edge(p):
            g=p.compose(U,V).integral(0)
            return g(1,0)-g(0,0)
        pp=edge(p*p)
        err+=hi*pp+2*edge(n*p)+edge(n*n)/lo
        q0+=lo*pp
        q1+=hi*pp
        r=(a*a-w/v*a*b)*pp/u
        s=b*b*pp/v
        need(min(r,s)>=0)
        g0-=r/lo
        g1-=r/hi
        j0-=s/lo
        j1-=s/hi
    need(Q(999,1000)<=m<=Q(1001,1000) and 0<=err)
    print(' E',rec['E'],'eta ~',math.sqrt(approx(err)),'Rayleigh error ~',approx(max(abs(q0/m-E),abs(q1/m-E))),'slope ~',approx(g0/m),approx(j0/m),flush=True)
    return E,m,err,max(abs(q0/m-E),abs(q1/m-E)),(g0/m,g1/m),(j0/m,j1/m)

def data():
    d=json.loads((Path(__file__).parent/'data.json').read_text())
    return [[mode(t,r,d['denominator']) for r in d[key]] for key,t in [('A',A),('B',B)]]


def run():
    for t in (A,B):
        u,v,w=t
        need((1+w*w/(v*v))/(u*u)+1/(v*v)<dec('4.8')**2)
    L=[[-59444378,60347182,5093886],[-104435408,104434216,41241573],
       [-143729400,140905203,109460391]]
    def cof(r,c):
        i,j=[k for k in range(3) if k!=r]
        x,y=[k for k in range(3) if k!=c]
        return (-1)**(r+c)*(L[i][x]*L[j][y]-L[i][y]*L[j][x])
    det=sum(L[0][k]*cof(0,k) for k in range(3))
    inv=max(sum(abs(cof(r,c)) for r in range(3)) for c in range(3))
    need(det == -445482740037090089754 and 10**6*inv<31*abs(det))
    print('determinant of linear part',det,'/ 10^18, inverse max-row-sum ~',10**6*inv/abs(det))
    a,b=data()
    need(len(a)==len(b)==4)
    for j,tab in enumerate([a,b]):
        for i,(E,m,err,e0,gu,gv) in enumerate(tab):
            lo=['16.56','43.88','85.85','144.635109' if j else '144.586794']
            hi=['16.58','43.89','85.86','144.635111' if j else '144.586796']
            need(dec(lo[i])<E<dec(hi[i]) and e0<dec('1e-12'))
            eta=dec('4.3e-6' if i<3 else '8.1e-6')
            need(err<eta**2)
            if i<3:
                for col,interval in ([(0,gu)] if j==0 else [(1,gu),(2,gv)]):
                    need(all(abs((-1)**j*z-Q(L[i][col],10**6))<dec('1e-6') for z in interval))
    need(all(abs(a[i][0]-b[i][0])<dec('1e-12') for i in range(3)))
    r=dec('1e-8')
    need(((dec('4.3e-6')*dec('1.001')+10*r*10)*dec('1.001'))<dec('5.4e-6'))
    need(((dec('8.1e-6')*dec('1.001')+10*r*13)*dec('1.001'))<dec('2e-5'))
    err=2*4*dec('5.4e-6')**2+3*dec('1e-12')+3*dec('1e-6')*r+2*100*86*r*r
    need(err<dec('2.5e-10') and 31*err<r)
    fourth=13*dec('2e-5')**2+10*r*145+dec('1e-12')
    need(fourth<dec('1.5e-5') and b[3][0]-a[3][0]-2*fourth>dec('.04828627'))
    print('Lower bound on fourth difference at unit parameter',b[3][0]-a[3][0]-2*fourth)
    need(13*dec('5.4e-6')**2+10*r*86+dec('1e-12') < dec('1e-5'))
    need(A[0]-r>(B[0]+r)*(B[1]+r))
    print('Supremum error envelope',err,'times 31 =',31*err,'<',r)
    print('All local finite checks passed.')

if __name__=='__main__':
    run()
