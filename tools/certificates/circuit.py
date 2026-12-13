"""Emit proof terms for arithmetic modulo a verified ideal."""
from reduction import *
import ast

class Circuit:
    def __init__(self,B):
        self.B=B
        self.decls=''
        self.proof=''
        self.cache={}
        self.count=0

    def reduce(self,d,p,proof,force=False):
        if not force and (len(p)<=2 or (len(p)<12 and all(m in self.B.standard for m in p))):
            return d,p,proof
        f,c=self.B.normal(p)
        e,q=clear(scaled(f,Q(1,d)))
        if not force and d==e and p==q:
            return d,p,proof
        self.count+=1
        i=self.count
        cert=lean_combo(scaled(c,e))
        self.decls+=f'def num{i} : Check.Fraction := {literal((e,q))}\ndef mul{i} : Cert := {literal(cert)}\n'
        self.proof+=f'  have a{i} := Rep.reduce (q := num{i}) (c := mul{i}) {proof} hb (by decide +kernel) (by decide +kernel)\n'
        return e,q,f'a{i}'

    def multiply(self,u,v,tag='mul',force=False):
        d,p,l=u
        e,q,r=v
        return self.reduce(d*e,product(p,q),f'(Rep.{tag} {l} {r})',force)

    def power(self,x,i):
        d,p,t=x
        sig=('^',t,i)
        if sig in self.cache: return self.cache[sig]
        if i==1:
            out=(d,p,f'(Rep.first {t})')
        elif i==2 or len(p)<=1:
            r={1:1}
            for _ in range(i): r=product(r,p)
            out=self.reduce(d**i,r,f'(Rep.pow {t} {i})')
        else:
            out=self.multiply(self.power(x,i//2),self.power(x,i-i//2),'joinPow')
        self.cache[sig]=out
        return out

    def eval(self,p,variables):
        def rec(e):
            if isinstance(e,ast.Name):
                return variables[e.id]
            if isinstance(e,ast.Constant):
                return 1,{1:e.value},f'(Rep.lit σ {e.value})' if e.value!=1 else '(Rep.one σ)'
            if isinstance(e,ast.UnaryOp):
                d,f,t=rec(e.operand)
                return d,scaled(f,-1),f'(Rep.neg {t})'
            left=rec(e.left)
            if isinstance(e.op,ast.Pow): return self.power(left,e.right.value)
            right=rec(e.right)
            if isinstance(e.op,ast.Mult):
                sig=('*',left[2],right[2])
                if sig not in self.cache:
                    self.cache[sig]=self.multiply(left,right)
                return self.cache[sig]
            d,f,t=left
            b,g,u=right
            ad=isinstance(e.op,ast.Add)
            op='add' if ad else 'sub'
            out=sumof(scaled(f,b),g,d if ad else -d)
            return self.reduce(d*b,out,f'(Rep.{op} {t} {u})') if (d*b).bit_length()>1800 or len(t)+len(u)>1600 else (d*b,out,f'(Rep.{op} {t} {u})')
        return self.reduce(*rec(ast.parse(str(p),mode='eval').body),force=True)

    def refute(self,x,hyp):
        d,p,t=x
        inverse=self.B.inverse(p)
        f,c=self.B.normal(product(inverse,p))
        assert f=={1:1}
        h={(0,m):v for m,v in inverse.items()}
        h.update({(i+1,m):-v for (i,m),v in c.items()})
        self.decls+='def finalRow : Cert := '+literal(lean_combo(h))+'\n'
        self.proof+=f'  intro {hyp}\n  exact (hb.cons ({t}.zero {hyp} rfl)).finish (c := finalRow) (by decide +kernel)\n'
