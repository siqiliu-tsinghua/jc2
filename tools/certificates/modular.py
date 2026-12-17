"""Sparse linear combinations over a prime field, checked in J2.Check.Modular."""
from math import prod
from linear import combine, lean_list, literal, split_check
from macaulay import monomials


def clean(p, prime):
    return {m: a % prime for m, a in p.items() if a % prime}


def minus(p, q, k, prime):
    combine(p, -k, q)
    return clean(p, prime)


class ModSpan:
    def __init__(self, prime):
        self.p = prime
        self.basis = {}

    def reduce(self, f, c=None):
        f, c = dict(f), {} if c is None else dict(c)
        for m, (q, a) in self.basis.items():
            k = f.get(m, 0)
            if k:
                f = minus(f, q, k, self.p)
                c = minus(c, a, k, self.p)
        return f, c

    def insert(self, f, c, order=None):
        f, c = self.reduce(f, c)
        if not f:
            return None
        if order is None:
            m = min(f)
        else:
            m = next((t for t in order if t in f), None)
            if m is None:
                return None
        k = pow(f[m], -1, self.p)
        self.basis[m] = ({t: a*k % self.p for t, a in f.items()},
                         {t: a*k % self.p for t, a in c.items()})
        return m


def echelon(rows, variables, prime):
    """Solve for the leading independent slots and retain residual constraints."""
    span, tail = ModSpan(prime), ModSpan(prime)
    for i, row in enumerate(rows):
        if span.insert(row, {i: 1}, variables) is None:
            tail.insert(*span.reduce(row, {i: 1}))
    solved = {m: span.reduce({m: 1}) for m in span.basis}
    return solved, list(tail.basis.values()), [m for m in variables if m not in solved]


def shifted(equations, weights, n):
    for i, (d, f) in enumerate(equations):
        if n < d:
            continue
        for exps in monomials(n-d, tuple(weights.values())):
            k = prod(m**e for m, e in zip(weights, exps))
            yield (i, k), {k*m: a for m, a in f.items()}


def ideal(equations, weights, degree, prime):
    span = ModSpan(prime)
    for t, f in shifted(equations, weights, degree):
        span.insert(f, {t: 1})
    return span


def split_mod_stage(name, row_count, count, row_width, proof_width, *, indexed=False):
    stage, split = (('indexedStage_of_rows', 'Index.rows_split') if indexed
                    else ('modStage_of_lines', 'lines_split'))
    return f"""  apply {stage} {name}
{split_check(split, row_count, row_width, branch=True)}
{split_check('modBatch_split', count, proof_width, branch=True)}"""


def lean_stage(n, rows, solved, residual, prime, *, expanded=None, width=4):
    """Optionally certify exact integer expansions before checking the combinations."""
    fresh = [(m,1,f) for m,(f,_) in solved.items()] + [(0,1,f) for f,_ in residual]
    certs = [[(i,1,a) for i,a in sorted(c.items())]
             for _,c in list(solved.values()) + residual]
    prev = 'start σ' if n == 1 else f'holds{n-1} h'
    witness = ''
    proof = '  decide +kernel'
    if expanded is not None:
        assert width > 0 and len(expanded) == len(rows)
        assert all(clean(p, prime) == q for p, q in zip(expanded, rows.values()))
        witness = f'\nprivate def expanded{n} : List Sum := {lean_list(expanded)}\n'
        proof = split_mod_stage(f'expanded{n}', len(rows), len(fresh), width, width)
    return f"""
def lines{n} : Lines := {literal(list(rows))}

def fresh{n} : Book := {lean_list(fresh)}

def certs{n} : List Combo := {lean_list(certs)}

def db{n} := fresh{n} ++ db{n-1}
{witness}
theorem step{n} : modStage {prime} system db{n-1} lines{n} fresh{n} certs{n} = true := by
{proof}

theorem holds{n} (h : Solution σ system) : Holds σ db{n} :=
  (h.modStage ({prev}) step{n}).append ({prev})
"""


def blocks(rows, width):
    return [rows[i:i+width] for i in range(0,len(rows),width)]


def cascade_cuts(rows, steps, width, term_budget=13000):
    """Keep public block boundaries and split expensive proofs internally.

    Estimate work by the number of input terms used by each combination,
    counting repeated uses. The first input row is last in the Lean table.
    """
    sizes = [len(row) for row in reversed(rows)]
    cuts = []
    for group in blocks(steps, width):
        prefix = []
        used = length = 0
        for _, row, combo in group:
            cost = sum(sizes[i] for i, _, _ in combo)
            if length and used + cost > term_budget:
                prefix.append(length)
                used = length = 0
            used += cost
            length += 1
            sizes.insert(0, len(row))
        cuts.append(prefix)
    return cuts


def lean_cascade(cuts):
    if not cuts:
        return "  decide +kernel"
    return "".join(f"  apply cascade_split {n}\n  · as_aux_lemma => decide +kernel\n"
                   for n in cuts) + "  as_aux_lemma => decide +kernel"


def lean_powers(weights, equations, prime, last, params, *, max_weight=None, signature=None):
    """Emit verifiable power memberships, specializing away each proved zero."""
    if signature is None:
        signature = f"{{P Q : Plane K}} {{{params} : K}} (g : Reduced P Q {params})"
    weights = dict(weights)
    body = f'\ndef constraints0 := residual db{last}\n'
    proof = ['  have r0 := hd.residual']
    gone = []
    while weights:
        choices = []
        for n in range(1, (max_weight or last)+1):
            basis = ideal(equations, weights, n, prime)
            for m, w in weights.items():
                if n % w:
                    continue
                left, combination = basis.reduce({m**(n//w):1})
                if not left:
                    size = sum(len(equations[i][1]) for i,_ in combination)
                    choices.append((size, m, combination))
            if choices:
                break
        _, x, cert = min(choices)
        k = n // weights.pop(x)
        grouped = blocks(blocks([(i,m,a) for (i,m),a in sorted(cert.items())], 5), 5)
        t = len(gone)
        body += f"""
def proof{t} : Groups := {lean_list(grouped)}

theorem power{t} : modPower {prime} constraints{t} {x} {k} proof{t} = true := by
  decide +kernel
"""
        proof.append(f'  have h{t} := r{t}.modPower power{t}')
        if weights:
            body += f'\ndef constraints{t+1} := constraints{t}.map (remove {x})\n'
            proof.append(f'  have r{t+1} : Zeroes σ constraints{t+1} := r{t}.erase h{t}')
        gone.append(x)
        equations = [(d,{m:a for m,a in f.items() if m % x}) for d,f in equations]
    body += f"""
def parameters : List ℕ := {literal(gone)}

theorem kill (hd : Holds σ db{last}) : ∀ i ∈ parameters, value σ i = 0 := by
{chr(10).join(proof)}
  intro i hi
  simp only [parameters,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with {'|'.join('rfl' for _ in gone)} <;> assumption

theorem all_clear : cleared db{last} parameters = true := by decide +kernel

theorem Reduced.contradiction {signature} : False := by
  have hd := holds{last} g.solution
  exact g.impossible hd (kill hd) all_clear
"""
    return body
