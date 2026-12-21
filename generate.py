"""Basis conversion for the optional witness search."""
from math import comb

def power(v,d,den):
    """Convert a triangular Jacobi expansion to unit-simplex monomials."""
    it=iter(int(round(float(t)*den)) for t in v)
    c=[[0]*(d-i+1) for i in range(d+1)]
    for i in range(d+1):
        t=[0]*(d-i+1)
        for j in range(d-i+1):
            a=next(it)
            for k in range(j+1):
                t[k]+=a*(-1)**(j-k)*comb(j,k)*comb(j+2*i+1+k,k)
        for l in range(i+1):
            factor=(-1)**(i-l)*comb(i,l)*comb(i+l,l)
            for z in range(i-l+1):
                weight=factor*(-1)**z*comb(i-l,z)
                for k,u in enumerate(t):
                    c[l][z+k]+=weight*u
    return c
