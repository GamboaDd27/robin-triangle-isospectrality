"""Optional floating-point reconstruction of the three search-box coordinates.
The verifier only uses the fixed rational centers and polynomials.
"""
import numpy as np
from scipy.linalg import eigh
from flux import forms
def cases(abc,w):
 x,u,v=abc
 return (x,1.,0.), (u,v,w)
def J(abc,w,d,b):
 def one(p):
    u,v,z=p
    m,A,C,B,_,_,_,D,E,G=forms(d)
    g,l=np.hypot(z,v),np.hypot(u-z,v)
    area=u*v
    k=A*(1+(z/v)**2)/u**2-C*z/(u*v**2)+B/v**2
    T=b*(u*D+g*E+l*G)/area
    e,X=eigh(k+T,m,subset_by_index=(0,3))
    du=-2*A*(1+(z/v)**2)/u**3+C*z/(u**2*v**2)+b*(D+(u-z)/l*G)/area-T/u
    dv=-2*(k-A/u**2)/v+b*(v/g*E+v/l*G)/area-T/v
    def prod(q):return np.sum(X*(q@X),axis=0)
    # Rayleigh quotient reduces cancellation of solver error
    return prod(k+T)/prod(m),prod(du),prod(dv)
 a,q=cases(abc,w)
 e,dx,_=one(a)
 f,du,dv=one(q)
 return e,f,np.array([dx,-du,-dv]).T[:3]
def fit(w,d,b=1.,z=None):
 if z is None:z=np.array([.219,.218,1.006])
 for i in range(4):
    e,f,M=J(z,w,d,b)
    z=z-np.linalg.solve(M,(e-f)[:3])
 return z,e,f,M

if __name__=='__main__':
    np.set_printoptions(precision=14)
    z,e,f,M=fit(.09,44,z=np.array([.217408922829369,.2159284372901,1.006081861472185]))
    print('Ritz centers in the order U_A, U_B, V_B')
    print([format(x,'.16f') for x in z])
    print('Spectra',e,f)
    print('Approximate Jacobian',M)
    print('Diagnostic only. All acceptance checks use the shipped rational data.')
