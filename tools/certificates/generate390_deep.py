"""Generate the common higher-order reference and its coefficient matrix.

Run python3 -B tools/certificates/generate390_deep.py at the repository root.
See docs/lean-eleven390.md for the weights and scaled variables.
"""

from generate390_flat import ROOT, blocks, pack
from generate390_joint import rows as lower, items
from math import comb

P,Q,R,S,Z = 9,64,177,94,178
LIMIT = 198
C = [
    [0,4,6,5,5,6,4,0],
    [0,3,1,2,2,1,3,0],
    [1,2,2,1,3,0,4,1],
    [0,6,2,4,4,2,6,0],
    [6,1,6,1,6,1,6,6],
    [4,3,4,3,4,3,4,0],
]
W = [0,0,1,4,6,4,1,0]


class Poly(dict):
    def __add__(self, other):
        if not isinstance(other, Poly):
            other = val(other)
        s = Poly(self)
        for k,b in other.items():
            v = (s.get(k,0)+b) % 49
            if not v:
                s.pop(k,None)
            else:
                s[k] = v
        return s

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly({k:a*other%49 for k,a in self.items() if (a*other)%49})
        s = {}
        for k,a in self.items():
            for j,b in other.items():
                if k+j < LIMIT:
                    s[k+j] = (s.get(k+j,0)+a*b) % 49
        return Poly({k:a for k,a in s.items() if a})

    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)

    def __sub__(self,other):
        return self+-other

    def __rsub__(self,other):
        return -self+other

    def __pow__(self,n):
        v=val(1)
        for _ in range(n):
            v=v*self
        return v


def val(c=1, k=0):
    return Poly({k:c%49}) if c%49 else Poly()


def times(f,g,n=55):
    return [sum(f[j]*g[i-j] for j in range(max(0,i+1-len(g)),min(len(f),i+1))) for i in range(n)]


def powers(h):
    h2=times(h,h)
    h4=times(h2,h2)
    return h2,h4,times(h4,h,49)


def lift(H):
    h=[]
    for i in range(55):
        j,k=divmod(i,7)
        v=H[j]*val([1,2,1,0,0,0,0][k],k*P)
        if 0<k<=6:
            v+=val(7*C[k-1][j],k*P)
        if k==1:
            v+=val(6*W[j],R)
        h.append(v)
    return h


def pure():
    H=[val(a) for a in (1,6,1,6,1,6,1,1)]
    H[2]+=val(1,Q)
    for it in range(12):
        h=lift(H)
        _,a,b=powers(h)
        # Solve the first four coefficients in a together with b[28]
        # by the inverse Jacobian modulo seven.
        u=[a[i] for i in [28,35,42,49]]+[b[28]]
        if not any(u):
            return H
        v=[(5*u[0]-4*u[4])*6]
        for i in range(4):
            v.append(2*(u[i]-sum(x*y for x,y in zip((2,3,2,4),v[::-1]))))
        H[3:]=[q-w for q,w in zip(H[3:],v)]
    raise AssertionError(u)


def at(h,i):
    return h[i] if i>=0 else 0


def table(h,v,z):
    h2,h4,h5=powers(h)
    h6=times(h4,h2)
    h7=times(h6,h)
    far=times(h6,[i*a for i,a in enumerate(h)])
    x=[sum(h[j]*(far[39+i-j]-j*h7[39+i-j])for j in range(i+1)) for i in range(16)]
    y=[sum((34+i-7*j)*h[j]*h6[34+i-j] for j in range(i+1)) for i in range(15)]

    def move(k,a,i):
        return (8*i+5*k-48)*a[i]+(8*i+4*k-56)*v*at(a,i-1)
    a=[move(1,h,i)for i in range(18)]
    b=[move(0,a,i)for i in range(18)]
    c=[6*(move(0,b,i)-5*b[i]-4*v*at(b,i-1)-12*z*at(h,i-2)
          -24*v*z*(i-8)*at(h,i-3))for i in range(18)]
    b=[2*z*(i-7)*at(h,i-2)-q for i,q in enumerate(b)]
    for w,m,n,end in [(b,7,37,2),(c,6,31,3)]:
        for j in range(end):
            w[:]=[(n+j)*q-w[j]*(n+j-m*(i-j))*at(h,i-j) for i,q in enumerate(w)]
    u=[]
    for i in range(6):
        u.append(-a[i]-sum(h[i-j]*u[j]for j in range(i)))
    f=times(u,u,6)
    f[2]-=z
    left=times(u,times(times(f,f,6),f,6),6)
    mean=sum(left[5-j]*(1-j)*f[j]for j in range(6))
    return h4[23:]+h5[28:],mean,b[2:],x,c[3:],y
def decomp(k):
    for l in range(2):
        for m in range(3):
            for n in range(2):
                for j in range(4):
                    t=k-(j*Q+l*R+m*S+n*Z)
                    if t>=0 and t%9==0:
                        return t//9,j,l,m,n
    raise ValueError(k)


def relevant(k,c):
    i,j,l,m,n=decomp(k)
    if l+m+n==0:
        return i+7*j+14*(not c%7)<=21
    if l:
        return not c%7==0 and i<2
    if not c%7 or j:return False
    return (m==1 and i<=2) or (m==2 and i==0) or (n and i<=1)


def kept(y):
    return {k:c for k,c in y.items()if relevant(k,c)}


def adjust(a):
    return [r-comb(10,j%7)*val(1,P*(j%7))*a[i-j%7] if j>=35 else r
           for i,r in enumerate(a) for j in [i-4]]




def vectors():
    # Columns: 7p^k,7epsilon,p^2 s,p z,(r p,r delta,7q),54 errors
    size=7
    a,m,b,x,c,y=table(lift(pure()),val(8,P)+val(1,S),val(1,Z))
    a=adjust(a)
    b=[r-37*38*6*val(1,5*P)*t for r,t in zip(b,x)]
    source0=b[0]
    b=[r-(6*b[0] if i==7 else b[0] if i in [0,14] else 0)for i,r in enumerate(b)]
    b[13]-=val(37*38,R)
    for i,l in [(2,6),(9,2)]:
        c[i]-=val(31*32*33*7*l,5*P)
        y[i]-=val(l,R)
    for i,l in [(3,2),(10,3)]:
        c[i]-=val(31*32*33*7*l,6*P)
    c[12]-=val(31*32*33*4,R)
    lo,obs=lower()
    def read(r,old=None):
        q=[0]*size
        for i,t in kept(r).items():
            if i==P*7:
                assert t%7==0
                q[0]=t//7
            elif i==2*P+S:
                q[2]=t
            elif i==P+Z:
                q[3]=t
            elif i==R+P:
                q[4]=t
            elif i==Q:
                assert t%7==0
                q[6]=t//7
            else:
                raise AssertionError((i,t,r))
        return [x%7 for x in q]+(list(old[4:]) if old is not None else [0]*54)
    eqs=[read(t,r) if i not in [39,46]else read(val(0)) for i,(t,r) in enumerate(zip(a,lo))]
    eqs+=[read(val(0),r) for r in lo[53:56]]
    # mean linear part, and p*low2 at index 0
    tmp=[val(0) for _ in range(55)]
    tmp[0]=val(1)
    tmp[5]=val(1,P)
    f=read(m)
    f[size+4]=table(tmp,0,0)[1].get(P,0)%7
    eqs.append(f)
    eqs.append(read(source0*val(1,P)))
    B=[read(t,r) for t,r in zip(b,obs[31:47])]
    for j,k in [(0,1),(7,6),(14,1)]:
        B[j][size:]=[(q-k*w)%7 for q,w in zip(B[j][size:],obs[31][4:])]
    B=[[t*6%7 for t in line]for line in B]
    B[3][1]=6
    B[10][1]=2
    D=[read(t,r)for t,r in zip(c,obs[47:62])]
    D=[[t*2%7 for t in line]for line in D]
    E=[read(t,r)for t,r in zip(y,obs[16:31])]
    return eqs+B+D+E



def emit():
    columns=vectors()
    assert len(columns)==104 and all(len(r)==61 for r in columns)
    h=lift(pure())
    terms="def reference : ℕ → Series.Terms\n"
    for i,ai in enumerate(h):
        t=[(decomp(k),v) for k,v in sorted(ai.items()) if v]
        terms+=f"  | {i} => "+str(t).replace(" ","")+"\n"
    terms+="  | _ => []"
    ns="J2.ThreeNinetyOne.Eleven.Septic.Block"
    header=f"""@[expose] public section
noncomputable section
namespace {ns}
"""
    data=f"""module

public import J2.ThreeNinetyOne.Eleven.SepticBlock

/-! # The higher-order reference and its common response matrix

Generated by tools/certificates/generate390_deep.py.
-/

{header}
{terms}

{items("matrix",map(pack,columns))}

end {ns}
"""
    (ROOT/"SepticBlockData.lean").write_text(data,encoding="utf-8")
    proof=f"""module

public import J2.ThreeNinetyOne.Eleven.SepticBlockData

/-! # Kernel checks of the higher-order expansion

Generated by tools/certificates/generate390_deep.py.
-/

{header}
theorem heads : ∀ i : Fin 55, Series.head (reference i) % 7 = Joint.entry true i := by
  decide +kernel

def aligned (i : ℕ) : Prop := Series.Valid 61 (table reference i) (matrix i)

instance (i : ℕ) : Decidable (aligned i) := by unfold aligned; infer_instance

{blocks([16,32,45,56,57,66,74,89,104])}

end {ns}
"""
    (ROOT/"SepticBlockProof.lean").write_text(proof,encoding="utf-8")


if __name__=="__main__":
    emit()
