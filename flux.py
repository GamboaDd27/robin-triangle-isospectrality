"""Optional numerical trial function and flux search."""
from functools import lru_cache

import numpy as np
from scipy.special import roots_legendre,eval_jacobi

def jacobi(n,a,z):
    """P_n^(a,0) and its derivative in z."""
    if not n:
        return np.ones_like(z),np.zeros_like(z)
    return eval_jacobi(n,a,0,z),.5*(n+a+1)*eval_jacobi(n-1,a+1,1,z)

@lru_cache(None)
def forms(degree):
    z,w=roots_legendre(degree+2)
    t=(z+1)*.5
    w=w*.5
    # Duffy coordinates u=(1-v)*q. All boundary points have v<1.
    q,v=np.meshgrid(t,t)
    w2=np.outer(w,w)*(1-v)
    q,v=q.ravel(),v.ravel()
    zeros=np.zeros_like(t)
    q=np.r_[q,t,zeros,1+zeros]
    v=np.r_[v,zeros,t,t]
    phi,du,dv=[],[],[]
    for i in range(degree+1):
        p,dp=jacobi(i,0,2*q-1)
        f=(1-v)**i
        for j in range(degree-i+1):
            g,dg=jacobi(j,2*i+1,2*v-1)
            phi.append(p*f*g)
            du.append(2*dp*f*g/(1-v))
            dv.append(2*dg*p*f+(2*q*dp-i*p)*f*g/(1-v))
    n=len(w2.ravel())
    a,b,c=np.stack((phi,du,dv))[:,:,:n]
    def prod(l,r):
        return (l*w2.ravel())@r.T
    def edge(e):
        return (e*w)@e.T
    return (prod(a,a),prod(b,b),prod(b,c)+prod(c,b),prod(c,c),prod(b,c),prod(b,a),prod(c,a),
            *(edge(e) for e in np.split(np.array(phi)[:,n:],3,axis=1)))
