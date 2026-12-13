"""Recreate the six signed-moment certificates for (110,165).

Run from the repository root with sympy 1.14 and python-flint 0.9.
The generated files require no Python installation for verification.
"""
from moments import profiles, normalized, small, law, Symmetric, reduction, arithmetic, real_case

if __name__ == '__main__':
    for name in profiles:
        normalized(name)
        if name in ('Pair','Mixed'):
            reduction(name,0)
            reduction(name,1)
        else:
            reduction(name)
        if name in ('Two','Pair','Mixed'):
            small(name)
        else:
            law(name)
            Symmetric(name).write()
            arithmetic(name)
        real_case(name)
