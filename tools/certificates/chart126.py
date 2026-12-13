"""Degree 126, local chart of multiplicity 5.

The exponents (a,b) here are ordered as w^a t^b, so Lean reads (b,a).
The layer plan follows the rectangular bracket calculation in the notes.
"""
import sympy as S
from sympy.polys.rings import ring
from collections import defaultdict
from math import comb

def add_bracket(output, P, Q):
    for (a, b), p in P.items():
        for (c, d), q in Q.items():
            determinant = a*d - b*c
            if determinant:
                index = (a+c-1, b+d-1)
                output[index] = output.get(index, 0) + determinant*p*q


def case126():
    rational = S.Rational
    p = [1, rational(5,4), rational(1,2), rational(1,12)]
    q = [1, 5, rational(16,3), rational(8,3), rational(2,3), rational(2,27)]

    def allowed_layers(e, scale):
        layers = defaultdict(dict)
        for a in range(7*e + 1):
            for b in range(14*e - 2*a + 1):
                k = 2*e - (3*b - 2*a)
                if k < 0:
                    continue
                value = None
                if 2*a+b == 14*e:
                    j = a - 5*e
                    value = scale*comb(2*e, j) if 0 <= j <= 2*e else 0
                layers[k][a,b] = value
        layers[2*e][0,0] = 0
        return layers

    P = allowed_layers(2, rational(1,12))
    Q = allowed_layers(3, rational(2,27))
    P[0] = {(1+3*k, 2+2*k): value for k, value in enumerate(p)}
    Q[0] = {(3*k, 2+2*k): value for k, value in enumerate(q)}
    Q[2][10,8] = 0
    return P, Q


def linear_plan(P, Q, limit):
    plan, parameters = [], []
    for k in range(1, limit + 1):
        unknowns = [(index, ab) for index, layer in enumerate((P[k], Q[k]))
                    for ab, value in sorted(layer.items()) if value is None]
        columns = []
        for index, ab in unknowns:
            column = {}
            if index == 0:
                add_bracket(column, {ab: 1}, Q[0])
            else:
                add_bracket(column, P[0], {ab: 1})
            columns.append(column)
        rows = sorted(set().union(*(col.keys() for col in columns)))
        matrix = S.zeros(len(rows), len(columns))
        for i, ab in enumerate(rows):
            for j, column in enumerate(columns):
                matrix[i,j] = column.get(ab, 0)
        reduced, pivots = matrix.row_join(S.eye(len(rows))).rref()
        pivots = [j for j in pivots if j < len(unknowns)]
        free = [j for j in range(len(unknowns)) if j not in pivots]
        names = [('pq'[unknowns[j][0]], *unknowns[j][1]) for j in free]
        parameters.extend(names)
        plan.append((unknowns, rows, reduced, pivots, free, names))
    return plan, parameters


def compute126(limit=24):
    solved = []
    p_layers, q_layers = case126()
    plan, parameters = linear_plan(p_layers, q_layers, limit)
    names = [f'{tag}{a}_{b}' for tag, a, b in parameters]
    ring_QQ, *generators = ring(','.join(names), S.QQ, order='grevlex')
    parameter = dict(zip(parameters, generators))
    P = [{ab: ring_QQ(v) for ab, v in p_layers[0].items()}]
    Q = [{ab: ring_QQ(v) for ab, v in q_layers[0].items()}]
    conditions, by_order = [], []
    for k, (keys, rows, reduced, pivots, free, names) in enumerate(plan, 1):
        pk = {ab: ring_QQ(v) for ab, v in p_layers[k].items() if v}
        qk = {ab: ring_QQ(v) for ab, v in q_layers[k].items() if v}
        residual = {}
        add_bracket(residual, pk, Q[0])
        add_bracket(residual, P[0], qk)
        for i in range(1, k):
            add_bracket(residual, P[i], Q[k-i])

        solution = [ring_QQ.zero for _ in keys]
        for j, name in zip(free, names):
            solution[j] = parameter[name]
        for i, j in enumerate(pivots):
            solution[j] = -sum((ring_QQ(reduced[i,len(keys)+a])*residual[ab]
                                for a, ab in enumerate(rows)
                                if reduced[i,len(keys)+a] and ab in residual), ring_QQ.zero)
            solution[j] -= sum((ring_QQ(reduced[i,c])*solution[c] for c in free
                                if reduced[i,c]), ring_QQ.zero)
        for (index, ab), value in zip(keys, solution):
            if value:
                if index == 0:
                    pk[ab] = value
                    add_bracket(residual, {ab: value}, Q[0])
                else:
                    qk[ab] = value
                    add_bracket(residual, P[0], {ab: value})
        for value in residual.values():
            if value:
                form = value.monic()
                if form not in conditions:
                    conditions.append(form)
        solved.append([(keys[j], solution[j]) for j in pivots])
        P.append(pk)
        Q.append(qk)
        by_order.append(len(conditions))
    return parameters, solved, conditions, by_order
