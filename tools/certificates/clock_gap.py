"""Triangular elimination and an exact power witness for a clock with a gap."""
from math import lcm, prod

from flint import fmpq_mpoly_ctx

from linear import clear, prime_labels
from macaulay import solve

LABEL = prime_labels()


def terms(p):
    entries = sorted((prod(b**n for n, b in zip(m, LABEL)), a) for m, a in p.items())
    return "["+",\n   ".join(f"({m},{a})" for m, a in entries)+"]"


def clock_gap(out, header, degree, other, offset, slope, exponent, title, proof):
    """Equations offset*A*B+2*X*A'*B-slope*X*A*B' = offset*A.

    The input has A(0)=1 and A'(0)=0. Eliminate B by increasing degree
    and solve for a power of the highest remaining coefficient of A.
    """
    count = degree + other + 2
    start = degree + 1
    done = other + 3
    ctx = fmpq_mpoly_ctx.get(tuple(f"x{i}" for i in range(count)))
    xs = ctx.gens()
    a, b = xs[:start], xs[start:]
    rows = [a[0]-1, a[1]]
    for n in range(degree+other):
        v = sum((offset+2*i-slope*(n-i))*a[i]*b[n-i]
                for i in range(max(0, n-other), min(degree, n)+1))
        rows.append(v-offset*a[n] if n < start else v)
    ds, values, constraints = [1]*count, list(xs), []
    def den(row):
        return lcm(*(prod(ds[i]**j for i, j in enumerate(m) if j) for m in row.monoms()))

    lean = header("Encode", title)
    lean += """variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}

def db0 : Book := []

"""
    for k, z in enumerate([0, 1]+list(range(start, count))):
        row = rows[k]
        scale = den(row)
        p = row.compose(*values)
        c = p.derivative(z)
        assert c.is_constant() and not c.is_zero()
        c = c.coeffs()[0]
        values[z] = xs[z]-p/c
        d, terms_z = clear(dict(values[z].terms()))
        ds[z] = d
        m, n = int((c/d).denominator), int((c/d).numerator)
        ns = str(n) if n > 0 else f"({n})"
        lean += f"""def fact{z} : Fact := (label {z},{d},
  {terms(terms_z)})
def db{k+1} : Book := fact{z}::db{k}

theorem step{k+1} (h : Holds σ db{k}) (hp : Zeroes σ base) : Holds σ db{k+1} :=
  h.nextRow (f := fact{z}) (i := {k}) (c := 2) (d := {scale}) (m := 1) (a := {m}) (b := {ns})
    hp (by rw [value_one];exact one_ne_zero) (by decide +kernel)

"""
    for i, row in enumerate(rows[done:], start=other+1):
        p = row.compose(*values)
        d, eq = clear(dict(p.terms()))
        assert all(sum(m[:2]+m[start:]) == 0 and sum(j*n for j, n in enumerate(m)) == i
                   for m in eq)
        constraints.append({m[2:start]: a for m, a in eq.items()})
        lean += f"""def eq{i} : Check.Sum :=
  {terms(eq)}

theorem vanish{i} (h : Holds σ db{done}) (hp : Zeroes σ base) : eval σ eq{i} = 0 :=
  h.nextZero (p := eq{i}) (i := {i+2}) (c := 2) (d := {den(row)}) (a := {d}) (b := -1)
    hp (by decide +kernel)

"""
    names = [f"eq{i}" for i in range(other+1, degree+other)]
    lean += "def constraints : List Check.Sum := ["+",".join(names)+"]\n\n"
    lean += """theorem equations (hp : Zeroes σ base) : Zeroes σ constraints := by
  have h0 : Holds σ db0 := by simp [db0,Holds]
"""
    for i in range(done):
        lean += f"  have h{i+1} := step{i+1} h{i} hp\n"
    lean += "  have hn : Zeroes σ [] := by simp [Zeroes]\n"
    term = f'hn.cons (vanish{degree+other-1} h{done} hp)'
    for i in reversed(range(other+1, degree+other-1)):
        sep = '\n    ' if len(term) > 40 and '\n' not in term else ' '
        term = '('+term+f').cons{sep}(vanish{i} h{done} hp)'
    namespace = lean.split('namespace ')[1].splitlines()[0]
    lean += f"  exact {term}\n\nend {namespace}\n"
    (out / "Triangular.lean").write_text(lean)

    weights = tuple(range(2, start))
    cut = exponent*degree
    scale, combo = solve(constraints, weights, cut+1, cut, (0,)*(degree-2)+(exponent,))
    code = lambda m: prod(b**n for b, n in zip(LABEL[2:], m))
    items = [f"({i},{code(m)},{v})" for (i, m), v in combo]
    chunks = ["["+",\n   ".join(items[j:j+6])+"]" for j in range(0, len(items), 6)]
    groups = ["["+",\n  ".join(chunks[j:j+5])+"]" for j in range(0, len(chunks), 5)]
    lean = header("Triangular", proof[0])
    lean += f"def multiple : ℕ := {scale}\n\n"
    lean += "def witness : Groups :=\n  ["+",\n  ".join(groups)+"]\n\n"
    (out / "Certificate.lean").write_text(lean + proof[1])
