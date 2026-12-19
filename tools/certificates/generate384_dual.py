"""Compute dual linear combinations of the two low rows of path 25.

All polynomial identities are checked separately in Lean. No rank or
irreducibility computation is used as a premise.
"""
from generate384_restore import (ctx, X, unpack, embed, cols, setup, recover,
                                 p, Term, Proofs, save as write, NS, SHORT, WIDTH)


def save(*args):
    write(*args,source='dual')

q = 6 if SHORT else 7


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
    cols0 = M[:-3] if SHORT else M
    piv,R = elimination(P,cols0)
    for i in range(len(M[0])):
        if i not in piv:
            continue
        assert all(sum((v*u[i]%P for v,u in zip(row,M)),P-P)==int(i==pvt)
                   for row,pvt in zip(R,piv))
    targets = [*range(39,46),0,1,22] if SHORT else [40,42,45,23]
    for j in targets:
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
    return Term(f'(tape {WIDTH} {name})',f,f'(Reads.table k {WIDTH} {name})',WIDTH,len(cols(f)))


def tag(t):
    return t.name.split()[-1][:-1]


def diff(t):
    name = tag(t)
    return Term(f'(dtape {WIDTH} 1 {name}.tail)',dx(t.a),
                f'(Reads.diff k {WIDTH} {name})',WIDTH,t.sy-1)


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
            body += f"""  have h{name} : variation {j} (poly k {WIDTH} {tag(f)}) (X^{i}) = poly k {WIDTH} col{name} := by
    rw [v{name},variation,divX_X_pow]
    norm_num [derivative_X_pow,map_ofNat]{chr(10)+'    ring' if i else ''}
"""
    return pf,bs,es,body


def short(i,j):
    s = f'quadratic a b (poly k {WIDTH} aData) (poly k {WIDTH} dData) (X^{i}) (X^{j})'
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
        (b*poly k {WIDTH} row{key}).coeff 36-(a*poly k {WIDTH} gap{key}).coeff 36)""")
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
    v = embed(unpack(l[36] if len(l)>36 else 0,2*WIDTH))
    return Term(f'(conv {WIDTH} {tag(c)} 36 {tag(a)})',v,
                f'(Reads.convolution k {WIDTH} {tag(a)} {tag(c)} 36)',2*WIDTH,0)


def coefficient(f):
    i = cols(f)[0]
    return Term(f'(Form.series {WIDTH} {i})',f,f'(Reads.series k {WIDTH} {i})',WIDTH,0)


def outer(s,t,m):
    """The four free coefficients of a cubic give ten quadratic terms."""
    return int(m==pairs(3).index((s,t)))


def probes(P,A,D,rows,cs):
    A,D = table('aData',A),table('dData',D)
    free = []
    for m,(left,right) in enumerate(rows):
        pf = Proofs(embed(P))
        a,b = pf.lit(f'alpha{m}',left),pf.lit(f'beta{m}',right)
        t = 4*x*a*A-3*(37*(b*D)-x*(diff(b)*D+b*diff(D)))
        f = 2*(37*(b*A)-x*(diff(b)*A+b*diff(A)))-x*b*diff(A)
        tl,fl = pf.lit(f'left{m}',t),pf.lit(f'right{m}',f)
        i,j = 37,37
        support = []
        more = ''
        if SHORT:
            if m<7:
                u,v = pairs(3)[m]
                support = [(conv(b,g)-conv(a,h)).a%pf.P for h,g in cs[-3:]]
                free.append(support)
                lin = '+\n      '.join(f'scalar k {WIDTH} {cols(c)[0]}*P.coeff {i}'
                                      for i,c in enumerate(support,1))
                goal = f'\n    P.coeff {u}*P.coeff {v}+({lin})*P.coeff 3 = 0'
            else:
                more = ' (hp : P = 0)'
                i,j = [(1,37),(2,37),(37,6)][m-7]
                goal = f'T.coeff {i} = 0' if i!=37 else 'F.coeff 6 = 0'
        else:
            j = 37 if m<3 else 7
            goal = f'P.coeff {m} ^ 2 = 0' if m<3 else 'F.coeff 7 = 0'
        proof = f"""theorem isolate{m} (k : K) {{P T F : K[X]}} (root : Reads k equation 0)
    (h : Lower {q} (poly k {WIDTH} aData) (poly k {WIDTH} dData) P T F){more} :{'' if goal.startswith(chr(10)) else ' '}{goal} := by
  have d : Dual (poly k {WIDTH} alpha{m}) (poly k {WIDTH} beta{m}) :=
    ⟨poly_degree k (by decide) _,poly_degree k (by decide) _⟩
"""
        proof += pf.eq(f'T{m}',t,tl)+pf.eq(f'F{m}',f,fl)
        proof += f"""  simp only [Nat.cast_ofNat] at vT{m} vF{m}
  have e := h.read (i := {i}) (j := {j}) d vT{m} vF{m} (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
"""
        if i==37:
            proof += '  have zt : T.coeff 37 = 0 := coeff_eq_zero_of_natDegree_lt (h.dt.trans_lt (by decide))\n'
        if j==37:
            proof += '  have zf : F.coeff 37 = 0 := coeff_eq_zero_of_natDegree_lt (h.df.trans_lt (by decide))\n'
        if more:
            zero = 'zt' if i==37 else 'zf'
            proof += f'  simpa [hp,{zero},quadratic,squareRow,variation] using e\n'
        else:
            args = pairs(9-q)
            ids = ','.join(f'c{l}{r}' for l,r in args)
            proof += f'  obtain ⟨{ids}⟩ := columns k root (poly k {WIDTH} alpha{m}) (poly k {WIDTH} beta{m})\n'
            names = []
            for (s,u),(gap,row) in zip(args,cs):
                term = outer(s,u,m) if SHORT else int(m==s==u)
                w = f'E{m}{s}{u}'
                if SHORT and u==3 and s>0:
                    term = coefficient(support[s-1])
                    move = ''
                else:
                    move = f",Nat.cast_{'one,← map_one' if term else 'zero,← map_zero'} (C : K →+* K[X])"
                proof += pf.eq(w,conv(b,row)-conv(a,gap),term)
                proof += f"""  rw [← map_sub{move}] at v{w}
  have h{s}{u} := c{s}{u}.trans (C_injective v{w})
"""
                names.append(f'h{s}{u}')
            proof += f"""  rw [zt,{'' if j==7 else 'zf,'}quad{9-q} _ _ _ _ (P := P) h.dp,{','.join(names)}] at e
  linear_combination e
"""
        save(f'Weights{m}',NS+'.Columns',pf.src,f'Dual multipliers {m} and their coefficient checks')
        save(f'Isolate{m}',NS+f'.Weights{m} '+NS+'.Evaluation J2.ThreeEightyFour.AtlasBilinear',
             proof,f'Read the isolated term of the low equations for pair {m}')
    return free


def unit(P,free):
    """A cubic combination of the seven quadrics gives the last coordinate cubed."""
    from generate384_atlas import data as packed
    from itertools import combinations_with_replacement
    zero = P-P
    cols0 = [tuple(sorted(t)) for t in combinations_with_replacement(range(4),3)]
    opts = [(j,i) for j in range(4) for i in range(7)]
    M = [[zero for _ in opts] for _ in cols0]
    for n,(j,i) in enumerate(opts):
        for (l,r),v in zip([pairs(3)[i],(1,3),(2,3),(3,3)],[zero+1]+[unpack(cols(g)[0]) for g in free[i]]):
            M[cols0.index(tuple(sorted((l,r,j))))][n] += v
    piv,R = elimination(P,M)
    mult = [zero for _ in opts]
    for t,row in zip(piv,R):
        mult[t] = row[-1]
    ax = [(1,0,0),(0,1,0),(0,0,1),(0,0,0)]
    def pack(terms):
        return packed({(i,*m):int(c) for m,g in terms for i,c in enumerate(g.coeffs()) if c})
    def exponent(u):
        return tuple(sum(ax[a][i] for a in u) for i in range(3))
    rem = []
    for u,row in zip(cols0,M):
        v = int(u==(3,3,3))-sum((x*y for x,y in zip(mult,row)),zero)
        g,r = divmod(v,P)
        assert not r
        rem.append((exponent(u),g))
    ans = [pack(rem)]+[pack([(ax[j],mult[opts.index((j,i))]) for j in range(4)]) for i in range(7)]
    tags = ['.snd','.third','.fourth','1']
    fs = []
    for (l,r),v in zip(pairs(3),free):
        ids = ' '.join(str(cols(x)[0]) for x in v)
        fs.append(f'quadForm {tags[l]} {tags[r]} {ids}')
    body = """def quadForm (a b : Form) (i j l : ℕ) :=
  a*b+(Form.series 43 i*.third+Form.series 43 j*.fourth+Form.series 43 l)

def conditions : List Form := [equation,
    """+',\n    '.join(fs)+"""]

def unitRows : Rows := [(1,[
    """+',\n    '.join(ans)+"""])]

theorem unit_check : batch (88,4,4) 43 5632 conditions 1 unitRows = true := by
  decide +kernel
"""
    save('Unit',NS+'.Columns',body,'A cubic consequence of the seven projected quadrics')


if __name__ == '__main__':
    P,A,D,rows = data()
    cs = entries(P,A,D)
    free = probes(P,A,D,rows,cs)
    if SHORT:
        unit(P,free)
