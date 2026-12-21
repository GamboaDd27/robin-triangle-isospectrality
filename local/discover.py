"""Optional search for polynomial witnesses on two fixed nearly matching triangles.
Execute from the bundle root with python -m local.discover > proposed.json.
"""
import json
import numpy as np
from scipy.linalg import eigh,solve
from flux import forms
from generate import power

def make(p,d):
    u,v,w=p
    m,a,c,b,t,h,j,D,E,G=forms(d)
    area=u*v
    l,g=np.hypot(u-w,v),np.hypot(w,v)
    # Physical derivative matrices, scaled by the area Jacobian.
    kx=a/u**2
    ky=(b-w/u*c+(w/u)**2*a)/v**2
    kxy=(t-w/u*a)/(u*v)
    A=h/u
    B=(j-w/u*h)/v
    H0,H1,H2=u/area*D,g/area*E,l/area*G
    T=kx+ky+H0+H1+H2
    _,p=eigh(T,m,subset_by_index=(0,3))
    e=np.sum(p*(T@p),axis=0)/np.sum(p*(m@p),axis=0)
    s=4
    S=kxy/s-v*w/g**2*H1+v*(u-w)/l**2*H2
    L=np.block([[m+kx/s+(v/g)**2*H1+(v/l)**2*H2,S],
                [S.T,m+ky/s+H0+(w/g)**2*H1+((u-w)/l)**2*H2]])
    rhs=-np.vstack((A,B))@p*(1+e/s)
    fx,fy=np.split(solve(L,rhs,assume_a='pos'),2)
    def rows(x):
        return [power(v,d,10**30) for v in x.T/np.sqrt(area)]
    return [dict(E=format(z,'.13f'),c=r,fx=f,fy=g) for z,r,f,g in zip(e,rows(p),rows(fx),rows(fy))]

if __name__=='__main__':
    print(json.dumps({'denominator':10**30,
        'A':make((.2174089230480102,1,0),44),
        'B':make((.2159284375046017,1.0060818614824194,.09),44)},indent=1))
