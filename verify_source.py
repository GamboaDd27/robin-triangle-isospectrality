"""Check the numerical appendix of the Robin preprint. Python 3.11+, standard library.
Run python3 -S verify_source.py [main.tex]. No imports from the proof archive.
Exact rational tests only. This checks certificates, not the analytic lemmas.
"""
from fractions import Fraction as F
from math import isqrt, lcm, factorial
from pathlib import Path
import sys
import json
import re

def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def add(*terms):
    out = {}
    for factor, poly in terms:
        for key,value in poly.items():
            out[key] = out.get(key,0) + factor*value
    return {key:value for key,value in out.items() if value}


def diff(p, axis):
    """Reference coordinate partial derivative."""
    return {(i-(axis==0),j-(axis==1)): value*(i,j)[axis]
            for (i,j),value in p.items() if (i,j)[axis]}


def bulk(p,q):
    """Reference triangle integral.
    For monomials u^i v^j on the reference simplex use i! j! / (i+j+2)!.
    """
    if not p or not q:
        return F(0)
    d = max(i+j for i,j in p)+max(i+j for i,j in q)
    f = [factorial(i) for i in range(d+3)]
    common = f[-1]
    weights = [[f[i]*f[j]*(common//f[i+j+2]) for j in range(d+1-i)]
               for i in range(d+1)]
    value = sum(x*sum(y*weights[i+k][j+l] for (k,l),y in q.items())
                for (i,j),x in p.items())
    return F(value,common)


def edge(p,q,e):
    """Unit parameter integral over the bottom, left or diagonal, respectively.
    The last edge uses the beta integral of t^i (1-t)^j directly.
    """
    if e in (0,1):
        p={ij:x for ij,x in p.items() if ij[1-e]==0}
        q={ij:x for ij,x in q.items() if ij[1-e]==0}
    if not p or not q:
        return F(0)
    d = max(i+j for i,j in p)+max(i+j for i,j in q)
    f = [factorial(i) for i in range(d+2)]
    common = f[-1]
    def weight(i,j):
        if e==0:
            return 0 if j else common//(i+1)
        if e==1:
            return 0 if i else common//(j+1)
        return f[i]*f[j]*(common//f[i+j+1])
    weights = [[weight(i,j) for j in range(d+1-i)] for i in range(d+1)]
    value = sum(x*sum(y*weights[i+k][j+l] for (k,l),y in q.items())
                for (i,j),x in p.items())
    return F(value,common)


A=(F(2174089230480102,10**16),F(1),F(0))
B=(F(2159284375046017,10**16),F(10060818614824194,10**16),F(9,100))
L=[[F(t) for t in row.split()] for row in
    ['-59.444378 60.347182 5.093886','-104.435408 104.434216 41.241573',
     '-143.729400 140.905203 109.460391']]

def bounds(d):
    k=10**24
    p=isqrt((d*k*k).numerator//(d*k*k).denominator)
    lo,hi=F(p,k),F(p+1,k)
    require(0<lo and lo*lo<=d<=hi*hi,'edge length')
    return lo,hi

def trial(t,r,den):
    a,b,w=t
    E=F(r['E'])
    # Clear enough denominators for physical derivatives and edge fluxes.
    scale=lcm(a.numerator,a.denominator,b.numerator,b.denominator,w.denominator,E.denominator)**4
    def raw(key):
        rows=r[key]
        require(len(rows)==45 and all(len(row)==45-i for i,row in enumerate(rows)),'degree')
        require(all(type(z) is int for row in rows for z in row),'integer coefficients')
        return {(i,j):scale*v for i,row in enumerate(rows) for j,v in enumerate(row) if v}
    def mul(c,p):
        q={k:c*v for k,v in p.items()}
        require(all(v.denominator==1 for v in q.values()),'denominator')
        return {k:v.numerator for k,v in q.items()}
    def dx(p):return mul(1/a,diff(p,0))
    def dy(p):return add((1,mul(1/b,diff(p,1))),(-1,mul(w/b,dx(p))))
    def I(p,q):
        return a*b*bulk(p,q)/(den*scale)**2
    def side(p,q,j):
        return edge(p,q,j)/(den*scale)**2
    p,x,y=map(raw,['c','fx','fy'])
    X,Y=dx(p),dy(p)
    m=I(p,p)
    require(F('.999')<m<F('1.001'),'mass')
    xx,xy,yy=I(X,X),I(X,Y),I(Y,Y)
    ex=add((1,x),(-1,X))
    ey=add((1,y),(-1,Y))
    div=add((1,dx(x)),(1,dy(y)),(1,mul(E,p)))
    res=I(ex,ex)+I(ey,ey)+I(div,div)/4
    qa=qb=xx+yy
    a1=a2=-2*(xx-w*xy/b)/a
    b1=b2=-2*yy/b
    # Outward normals multiplied by length, followed by numerators of
    # the two partial derivatives of edge length with respect to a and b.
    for j,(s,t,da,db) in enumerate([(0,-a,a,0),(-b,w,0,b),(b,a-w,a-w,b)]):
        lo,hi=bounds(s*s+t*t)
        p2=side(p,p,j)
        z=add((1,mul(s,x)),(1,mul(t,y)))
        res+=side(z,z,j)/lo+2*side(z,p,j)+hi*p2
        qa+=lo*p2
        qb+=hi*p2
        a1+=(da/hi-hi/a)*p2
        a2+=(da/lo-lo/a)*p2
        b1+=(db/hi-hi/b)*p2
        b2+=(db/lo-lo/b)*p2
    require(max(abs(qa/m-E),abs(qb/m-E))<F('1e-12'),'Rayleigh error')
    return E,res,(a1/m,a2/m),(b1/m,b2/m)

def inverse():
    # Exact rational Gaussian elimination with the identity on the right.
    aug=[r+[F(i==j) for j in range(3)] for i,r in enumerate(L)]
    for i in range(3):
        q=aug[i][i]
        aug[i]=[x/q for x in aug[i]]
        for j in range(3):
            if j!=i:aug[j]=[x-aug[j][i]*y for x,y in zip(aug[j],aug[i])]
    require(max(sum(abs(y) for y in r[3:]) for r in aug)<31,'inverse bound')

def appendix(src):
    text = src.read_text(encoding="utf-8")
    parts = text.split('% BEGIN NUMERICAL APPENDIX')
    require(len(parts)==2 and parts[1].count('% END NUMERICAL APPENDIX')==1,'appendix markers')
    entries = parts[1].split('% END NUMERICAL APPENDIX')[0].splitlines()
    d = {'denominator':10**30, 'A':[], 'B':[]}
    lines = iter(x.split() for x in entries if x.startswith(('% E ', '% ROW ')))
    for name in 'AB':
        for mode in range(1,5):
            e=next(lines)
            require(len(e)==5 and e[:4]==['%','E',name,str(mode)],'energy header')
            require(re.fullmatch(r"\d+\.\d{13}",e[4]) is not None,'decimal format')
            rec={'E':e[4]}
            for key in ['c','fx','fy']:
                rec[key]=[]
                for i in range(45):
                    row=next(lines)
                    require(row[:6]==['%','ROW',name,str(mode),key,str(i)],'coefficient order')
                    require(len(row[6:])==45-i,'coefficient row length')
                    rec[key].append(list(map(int,row[6:])))
            d[name].append(rec)
    require(next(lines,None) is None,'extra rows')
    for i in range(4):
        line=str(i+1)+' & $'+d['A'][i]['E']+'$ & $'+d['B'][i]['E']+'$'
        require(line in parts[0],'printed E vs. appendix')
    for z in ['0.2174089230480102','0.2159284375046017','1.0060818614824194']:
        require(z in parts[0],'center in source')
    for row in L:
        require('&'.join(str(int(10**6*c)) for c in row) in parts[0],'linear part in source')
    print('Read 8 energies, 24 arrays and 24840 integer coefficients.',flush=True)
    return d


def bands():
    K=F('161.001')
    cuts=list(map(F,('0','.237','.483','.735','1')))
    rows=[('.218','.239','.04','4','.833','.911','.0017'),
          ('.167','.248','.13','9','.913','.950','.0057'),
          ('.113','.254','.20','15','.928','.957','.0104'),
          ('.058','.267','.25','32','.964','.934','.0310')]
    for u,v,w in (A,B):
        require((w*w-u*w+u*u/3)/v**2 <= F('.127')**2,'shear')
        for i,vals in enumerate(rows):
            a,h,g,c,tmax,bmax,m=map(F,vals)
            require(u*(1-cuts[i]) <= a and v*(cuts[i+1]-cuts[i])<=h,'band size')
            b=(K-c)*h*h/F('9.85')
            d=1-g-K*a*a/F('9.85')
            require(c*(a/2+a*a/(12*g))<=tmax<1,'side cost')
            require(0<b<=bmax<1 and (1-b)*d-F('.127')**2*b>=m>0,'band margin')
    print('Both sets of band constants passed.')


def envelope(rows):
    r=F('1e-8')
    require(A[0]-r>(B[0]+r)*(B[1]+r),'area')
    require((1-10*r)*F('161.001')>161,'fifth cutoff')
    require((F('4.3e-6')*F('1.001')+10*r*10)*F('1.001')<F('5.4e-6'),'modes 1-3')
    require((F('8.1e-6')*F('1.001')+10*r*13)*F('1.001')<F('2e-5'),'mode 4')
    require(F('.999')*F('1.001')**2>1 and (1-10*r)*F('1.001')**2>1,'normalizers')
    for es in rows:
        for i,e in enumerate(es):
            g=[27,27,41,14][i]
            require(161-e>g and all(abs(e-f)-F('.01')>g for k,f in enumerate(es) if k!=i),'gap')
            require((1+F('.01')/g)*(1+(e+4)/g)<(4 if i<3 else 13),'spectral factor')
    err=8*F('5.4e-6')**2+3*F('1e-12')+3*F('1e-6')*r+200*86*r*r
    require(err<=F('2.3803e-10') and 31*err<r,'fixed point envelope')
    sep=rows[1][3]-rows[0][3]-2*(13*F('2e-5')**2+10*r*145+F('1e-12'))
    require(sep>F('.04828627'),'fourth mode separation')
    det=sum(L[0][i]*(L[1][(i+1)%3]*L[2][(i+2)%3]-L[2][(i+1)%3]*L[1][(i+2)%3]) for i in range(3))
    require(det==F(-445482740037090089754,10**18),'determinant')
    print('Error bound',err,'and fourth difference lower bound',sep)


if __name__=='__main__':
    inverse()
    bands()
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('paper')/'main.tex'
    d=appendix(path)
    if len(sys.argv)==1:
        require(d==json.loads(Path(__file__).with_name('local').joinpath('data.json').read_text()),'TeX and JSON')
        print('All TeX records match local/data.json.',flush=True)
    rows=[]
    for j,t in enumerate((A,B)):
        data=d['AB'[j]]
        require(len(data)==4,'mode count')
        vals=[]
        for i,r in enumerate(data):
            E,res,du,dv=trial(t,r,d['denominator'])
            require(0<=res<(F('4.3e-6') if i<3 else F('8.1e-6'))**2,'dual residual')
            low=['16.56','43.88','85.85','144.586794' if j==0 else '144.635109']
            high=['16.58','43.89','85.86','144.586796' if j==0 else '144.635111']
            require(F(low[i])<E<F(high[i]),'window')
            if i<3:
                for l,interval in ([(0,du)] if j==0 else [(1,du),(2,dv)]):
                    require(all(abs((-1)**j*x-L[i][l])<F('1e-6') for x in interval),'slope')
            vals.append(E)
            print('Triangle','AB'[j],'mode',i+1,'passed',flush=True)
        rows.append(vals)
    require(all(abs(rows[1][i]-rows[0][i])<F('1e-12') for i in range(3)),'center agreement')
    envelope(rows)
    print('All numerical appendix checks passed.')
