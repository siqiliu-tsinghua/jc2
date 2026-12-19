"""Compute dual linear combinations of the two low rows of path 25.

All polynomial identities are checked separately in Lean. No rank or
irreducibility computation is used as a premise.
"""
from generate384_restore import (ctx, X, unpack, embed, cols, setup, recover,
                                 p, Term, Proofs, save as write, NS)


def save(*args):
    write(*args,source='dual')

q = 7


def dx(a):
    return a.derivative(1)


def pairs(d):
    return [(i,j) for j in range(d+1) for i in range(j+1)]


def basis(j,A,i):
    return 4*X**i*dx(A)-(j*(i+1)*A*X**(i-1) if i else 0)


def quadratics(A,D,d):
    bs = [basis(2,A,i) for i in range(d+1)]
    es = [basis(3,D,i) for i in range(d+1)]
    def pair(i,j):
        return bs[i]*dx(es[j])-2*dx(bs[i])*es[j]
    return [(bs[i]*bs[j]*(1+(i!=j)),pair(i,j)+(pair(j,i) if i!=j else 0))
            for i,j in pairs(d)]


def columns(A,D,q):
    for i in range(1,17):
        yield 4*A*X**i,-3*i*D*X**(i-1)
    for i in range(q+17):
        yield 0*X,(2*i*A*X**(i-1) if i else 0)-dx(A)*X**i
    for f,g in quadratics(A,D,9-q):
        yield -f,g


def matrix(P,A,D,q):
    def pad(a,lo,hi):
        l = cols(a)
        return [unpack(l[i],P.degree()*2)%P if i<len(l) else P-P for i in range(lo,hi+1)]
    return [pad(f,15,2*q+16)+pad(g,1,3*q+15) for f,g in columns(A,D,q)]


def elimination(P,M):
    """Eliminate columns over a finite algebra using only unit pivots."""
    l,n = len(M),len(M[0])
    zero = P-P
    A = [r[:] + [zero+int(i==j) for j in range(l)] for i,r in enumerate(M)]
    piv = []
    for i in range(l):
        for j in range(n):
            if j in piv or not A[i][j]:
                continue
            g,s,_ = A[i][j].xgcd(P)
            if g==1:
                break
        else:
            raise ValueError(i,[int(a.degree()) for a in A[i][:n] if a])
        piv.append(j)
        a = A[i] = [(s*v)%P for v in A[i]]
        for k in range(l):
            if k!=i and A[k][j]:
                u = A[k][j]
                A[k] = [v-(w*u)%P if w else v for v,w in zip(A[k],a)]
    return piv,[a[n:] for a in A]


def combine(P,M,q):
    piv,R = elimination(P,M)
    for i in range(len(M[0])):
        if i not in piv:
            continue
        assert all(sum((v*u[i]%P for v,u in zip(row,M)),P-P)==int(i==pvt)
                   for row,pvt in zip(R,piv))
    for j in [len(M)-len(pairs(9-q))+pairs(9-q).index((i,i)) for i in range(10-q)]+[16+q]:
        w = [P-P for _ in M[0]]
        for i,row in zip(piv,R):
            w[i] = row[j]
        n = 2*q+2
        a = sum((embed(x)*X**(21-i) for i,x in enumerate(w[:n])),X-X)
        b = sum((embed(x)*X**(35-i) for i,x in enumerate(w[n:])),X-X)
        yield a,b


def data():
    params = setup()
    _,_,A,D = recover(params)
    P = params[0]
    M = matrix(P,A.a,D.a,q)
    rows = list(combine(P,M,q))
    return P,A.a,D.a,rows


def table(name,f):
    return Term(f'(tape 133 {name})',f,f'(Reads.table k 133 {name})',133,len(cols(f)))


def tag(t):
    return t.name.split()[-1][:-1]


def diff(t):
    name = tag(t)
    return Term(f'(dtape 133 1 {name}.tail)',dx(t.a),
                f'(Reads.diff k 133 {name})',133,t.sy-1)


x = Term('Form.snd',X,'(Reads.var k)',0,1)


def monomial(i):
    if i==0:
        return 1
    return x if i==1 else x*monomial(i-1)


def angular(P,A,D):
    pf = Proofs(embed(P))
    a,d = table('aData',A),table('dData',D)
    body = ''
    bs,es = [],[]
    for i in range(10-q):
        for c,f,l,j in [('B',a,bs,2),('E',d,es,3)]:
            name = f'{c}{i}'
            v = 4*monomial(i)*diff(f)
            if i:
                v = v-j*(i+1)*f*monomial(i-1)
            w = pf.lit('col'+name,v)
            l.append(w)
            body += pf.eq(name,w,v)
            body += f"""  have h{name} : variation {j} (poly k 133 {tag(f)}) (X^{i}) = poly k 133 col{name} := by
    rw [v{name},variation,divX_X_pow]
    norm_num [derivative_X_pow,map_ofNat]{chr(10)+'    ring' if i else ''}
"""
    return pf,bs,es,body


def short(i,j):
    s = f'quadratic a b (poly k 133 aData) (poly k 133 dData) (X^{i}) (X^{j})'
    return s if i==j else s+' +\n        '+short(j,i) if i<j else s


def entries(P,A,D):
    pf,bs,es,body = angular(P,A,D)
    cs = []
    goals,steps = [],[]
    def u(i,j):
        return bs[i]*diff(es[j])-2*diff(bs[i])*es[j]
    for i,j in pairs(9-q):
        key = f'{i}{j}'
        g = u(i,j) if i==j else u(i,j)+u(j,i)
        f = bs[i]*bs[j] if i==j else bs[i]*bs[j]+bs[j]*bs[i]
        fg = pf.lit('gap'+key,f),pf.lit('row'+key,g)
        cs.append(fg)
        body += pf.eq('Gap'+key,fg[0],f)+pf.eq('Row'+key,fg[1],g)
        goals.append(f"""({short(i,j)} =
        (b*poly k 133 row{key}).coeff 36-(a*poly k 133 gap{key}).coeff 36)""")
        terms = list(dict.fromkeys([f'hB{i}',f'hB{j}',f'hE{i}',f'hE{j}']))
        steps.append(f"""  · simp only [quadratic,squareRow,{','.join(terms)},vGap{key},vRow{key},
      Nat.cast_ofNat,coeff_sub{',mul_add,coeff_add' if i!=j else ''}]""" +
                     ('\n    ring' if i!=j else ''))
    save('Columns',NS+'.Tables J2.ThreeEightyFour.AtlasWindow',pf.src,
         'Quadratic columns of the lower angular equations')
    out = """theorem columns (k : K) (root : Reads k equation 0) (a b : K[X]) :
    """+' ∧\n    '.join(goals)+' := by\n'+body+'  refine ⟨'+','.join(['?_']*len(cs))+'⟩\n'+'\n'.join(steps)
    save('Evaluation',NS+'.Columns',out,'Evaluate the quadratic form on monomials')
    return cs


def conv(a,c):
    l = cols(a.a*c.a)
    v = embed(unpack(l[36] if len(l)>36 else 0,270))
    return Term(f'(conv 133 {tag(c)} 36 {tag(a)})',v,
                f'(Reads.convolution k 133 {tag(a)} {tag(c)} 36)',266,0)


def probes(P,A,D,rows,cs):
    A,D = table('aData',A),table('dData',D)
    for m,(left,right) in enumerate(rows):
        pf = Proofs(embed(P))
        a,b = pf.lit(f'alpha{m}',left),pf.lit(f'beta{m}',right)
        t = 4*x*a*A-3*(37*(b*D)-x*(diff(b)*D+b*diff(D)))
        f = 2*(37*(b*A)-x*(diff(b)*A+b*diff(A)))-x*b*diff(A)
        tl,fl = pf.lit(f'left{m}',t),pf.lit(f'right{m}',f)
        i,j = 37,37 if m<3 else 7
        goal = f'P.coeff {m} ^ 2 = 0' if m<3 else 'F.coeff 7 = 0'
        proof = f"""theorem isolate{m} (k : K) {{P T F : K[X]}} (root : Reads k equation 0)
    (h : Lower 7 (poly k 133 aData) (poly k 133 dData) P T F) : {goal} := by
  have d : Dual (poly k 133 alpha{m}) (poly k 133 beta{m}) :=
    ⟨poly_degree k (by decide) _,poly_degree k (by decide) _⟩
"""
        proof += pf.eq(f'T{m}',t,tl)+pf.eq(f'F{m}',f,fl)
        proof += f"""  simp only [Nat.cast_ofNat] at vT{m} vF{m}
  have e := h.read (i := {i}) (j := {j}) d vT{m} vF{m} (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
  have zt : T.coeff 37 = 0 := coeff_eq_zero_of_natDegree_lt (h.dt.trans_lt (by decide))
  have zf : F.coeff 37 = 0 := coeff_eq_zero_of_natDegree_lt (h.df.trans_lt (by decide))
  obtain ⟨c00,c01,c11,c02,c12,c22⟩ := columns k root (poly k 133 alpha{m}) (poly k 133 beta{m})
"""
        names = []
        for (s,u),(gap,row) in zip(pairs(2),cs):
            goal = int(m==s==u)
            w = f'E{m}{s}{u}'
            proof += pf.eq(w,conv(b,row)-conv(a,gap),goal)
            proof += f"""  rw [← map_sub,Nat.cast_{'one,← map_one' if goal else 'zero,← map_zero'} (C : K →+* K[X])] at v{w}
  have h{s}{u} := c{s}{u}.trans (C_injective v{w})
"""
            names.append(f'h{s}{u}')
        proof += f"""  rw [zt,{'' if j==7 else 'zf,'}quad2 _ _ _ _ (P := P) h.dp,{','.join(names)}] at e
  linear_combination e
"""
        if j==7:
            proof = '\n'.join(l for l in proof.splitlines() if 'have zf :' not in l)
        save(f'Weights{m}',NS+'.Columns',pf.src,f'Dual multipliers {m} and their coefficient checks')
        save(f'Isolate{m}',NS+f'.Weights{m} '+NS+'.Evaluation J2.ThreeEightyFour.AtlasBilinear',
             proof,f'Read the isolated term of the low equations for pair {m}')


if __name__ == '__main__':
    P,A,D,rows = data()
    cs = entries(P,A,D)
    probes(P,A,D,rows,cs)
