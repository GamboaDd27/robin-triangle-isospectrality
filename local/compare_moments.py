"""Check all 136 rational numbers in the eight Lean records independently.
Uses polynomial antiderivatives and parses Tables.lean without its exporter.
"""
import json,re
from pathlib import Path
from fractions import Fraction as R
from local.check import A,B,Q,X,Y,Z,ctx,dec

def independent(rec,d,p):
    u,v,w=p
    def poly(k):
        return ctx.from_dict({(i,j):Q(c,d) for i,row in enumerate(rec[k]) for j,c in enumerate(row)})
    def integral(f):
        g=f.integral(1)
        x=(g.compose(X,1-X)-g.compose(X,Z)).integral(0)
        return u*v*(x(1,0)-x(0,0))
    def dx(f):return f.derivative(0)/u
    def dy(f):return (f.derivative(1)-w*dx(f))/v
    t,a,b=map(poly,('c','fx','fy'))
    x,y=dx(t),dy(t)
    xx,xy,yy=map(integral,(x*x,x*y,y*y))
    m=integral(t*t)
    err=integral((x-a)**2+(y-b)**2+(dx(a)+dy(b)+dec(rec['E'])*t)**2/4)
    side=[]
    for h,k,i,j in ((0,-u,X,Z),(v,u-w,1-X,X),(-v,w,Z,X)):
        def edge(f):
            g=f.compose(i,j).integral(0)
            return g(1,0)-g(0,0)
        z=h*a+k*b
        err+=2*edge(t*z)
        P=edge(t*t)
        side.extend([P,edge(z*z),(h*h-h*k*w/v)*P/u,k*k*P/v])
    return [R(str(e)) for e in [m,xx+yy,err,2*(xx-w*xy/v)/u,2*yy/v]+side]

def run():
    root=Path(__file__).resolve().parent
    data=json.loads((root/'data.json').read_text())
    text=(root.parent/'Lean'/'Tables.lean').read_text()
    for side,p in [('A',A),('B',B)]:
        for i,r in enumerate(data[side],1):
            key=f'record{side}{i}'
            chunk=text.split('def '+key+' : Record :=')[1].split('theorem')[0]
            row=list(map(R,re.findall(r'-?\d+(?:/\d+)?',chunk)))
            other=independent(r,data['denominator'],p)
            if len(row)!=17 or row!=other:raise ArithmeticError(key+' mismatch')
            print(key,'17/17 rational moments agree',flush=True)
    print('All eight Lean records agree with independent integration.')
if __name__=='__main__':run()
