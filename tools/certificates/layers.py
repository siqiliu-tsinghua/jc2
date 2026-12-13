"""Sparse coefficient layers in which the new variables enter linearly."""
from linear import Span, clear, expand, form, lean_list, product, stage


def solve_layer(rows, db, unknown):
    """Return solved slots, and a basis of residual equations."""
    span = Span([expand(db, row)[1] for row in rows.values()], unknown)
    facts = []
    for x in sorted(unknown.intersection(span.basis)):
        rem, _ = span.reduce({x: 1})
        facts.append((x, *clear(rem)))
    for t, (row, _) in span.basis.items():
        if t not in unknown:
            facts.append((0, 1, clear(row)[1]))
    return facts


def conclude(db, multipliers, target):
    """Express -target using monomial multiples of residual equations."""
    rows, index = [], []
    for i, f in enumerate(db):
        for m in multipliers(i, f):
            rows.append(product(form(f), {m: 1}))
            index.append((i, m))
    d, c = Span(rows, {target}).proof({target: -1})
    return d, [(*index[i], a) for i, _, a in c]


def lean_layer(k, rows, db, fresh, system='system'):
    lines, certs = stage(rows, db, fresh)
    step = 'start σ' if k == 1 else f'holds{k-1} h'
    return f"""
def rows{k} : Lines := {lean_list(lines)}

def facts{k} : Book := {lean_list(fresh)}

def certs{k} : List Cert := {lean_list(certs)}

theorem ok{k} : Check.stage {system} db{k-1} rows{k} facts{k} certs{k} = true := by
  decide +kernel

def db{k} : Book := facts{k} ++ db{k-1}

theorem holds{k} (h : Solution σ {system}) : Holds σ db{k} :=
  h.step ({step}) ok{k}
"""
