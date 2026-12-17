"""Generate kernel checks for a coefficient of a fractional power at a terminal face."""
from pathlib import Path
from linear import combine, literal
from reduction import PRIMES, shift
from saturate import lean_cancellations, search


def power(p, r, m, e, d):
    """Euler recurrence for the first d+1 coefficients of f^(e/r)."""
    g = [{1: 1}]
    for i in range(1, d+1):
        f = {}
        for j in range(1, min(m, i)+1):
            combine(f, ((e+r)*j-r*i)*pow(r*i, -1, p), shift(g[i-j], PRIMES[j-1]))
        g.append({a: b % p for a, b in f.items() if b % p})
    return g


def jet_certificate(namespace, title, p, r, s, m, n, e, d, cap, name, shared=None):
    """Rule out the m-1 prescribed gaps of f^(s/r) together with [x^d] f^(e/r)=0."""
    main = power(p, r, m, s, m+n-1)
    unit = power(p, r, m, e, d)
    inputs = main[n+1:] + [unit[d]]
    steps = search(inputs, PRIMES[:m], p, cap)
    last = PRIMES[m-1]
    assert all(x == last for x, _, _ in steps)
    extra = f"public import J2.{shared}\n" if shared else ""
    imports, body = lean_cancellations(inputs, steps, p, 'J2.Check.Saturate',
                                        'constraints', 'exclude')
    extra += imports
    opening = f" {shared.rsplit('.', 1)[0]}.Cert" if shared else ""
    out = f"""module

public import J2.Check.Jet
public import J2.Check.Saturate
{extra}
/-! # The ({m},{n}) face in characteristic {p}

{title} -/

@[expose] public section
namespace J2.{namespace}
open Check{opening}

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

variable {{K : Type*}} [Field K] [CharP K {p}] {{σ : ℕ → K}}

"""
    if not shared:
        out += 'def label : ℕ → ℕ\n'
        for i, v in enumerate([1, *PRIMES[:m]]):
            out += f'  | {i} => {v}\n'
        out += '  | _ => 0\n\n'
    for key, exponent, series in [(name, s, main), ('unit', e, unit)]:
        out += f'def {key} : ℕ → Check.Sum\n'
        for i, poly in enumerate(series):
            out += f'  | {i} => {literal(poly)}\n'
        out += f"""  | _ => []

theorem {key}_test : jetTest {p} {exponent} {r} {len(series)} label {key} = true := by decide +kernel

"""
    rows = [f'{name} {i}' for i in range(n+1, m+n)] + [f'unit {d}']
    out += 'def constraints : List Check.Sum :=\n  ['+','.join(rows)+']\n\n'
    out += body + f'end J2.{namespace}\n'
    Path('J2', *namespace.split('.')).with_suffix('.lean').write_text(out)
    print(f'{len(steps)} cancellations, {sum(len(sol) for _, _, sol in steps)} multipliers')
