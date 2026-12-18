"""Finite power tables for the fourteenfold angles, rechecked by Sheet.valid."""

from response import Poly, column, dot


def times(f, g, n=25):
    return [dot(f, g, k) for k in range(n)]


def powers(f, exponent, n):
    if exponent == 1:
        return [f[:n]+[Poly()]*(n-len(f))]
    rows = powers(f, exponent//2, n)
    product = times(rows[0], rows[0], n)
    if exponent % 2:
        product = times(product, f, n)
    return [product]+rows


def code(f):
    return "["+",\n    ".join(str(t).replace(" ", "") for t in column(f))+"]"


def sheet(name, f, p):
    short, high = {25: (94, 33), 5: (19, 8)}[p]
    rows = []
    for kind, k, n in [("Low", short, 6), ("High", high, 25)]:
        labels = []
        for i, row in enumerate(powers(f, k, n)):
            label = f"{name}{kind}{i}"
            labels.append(label)
            yield f"def {label} : Code :=\n  {code(row)}\n"
        rows.extend((labels[0], "[" + ",".join(labels[1:]) + "]"))
    yield f"def {name} : Sheet :=\n  ⟨" + ",\n    ".join(rows) + "⟩\n"


def sheet_proof(name):
    """Keep the kernel reductions of the successive power checks separate."""
    return f"""by
  simp only [Sheet.valid, {name}, Form.chain, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel"""
