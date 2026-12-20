#!/usr/bin/env python3
"""Normalize both local laws mod 29. Every change of coefficients is proved
by a linear combination in LocalRows.lean.
"""
from pathlib import Path
from contextlib import redirect_stdout
import re


def laws(c):
    path = Path('J2/Fourteen392/Laws.lean')
    source = path.read_text()
    vals = source.split('def ' + c + 'Law')[1].split('| _ =>')[0]
    ds = source.split('def ' + c + 'Div')[1].split('| _ =>')[0]
    for i, line in enumerate(re.split('\\| [0-4] =>', vals)[1:]):
        d = int(re.split('\\| [0-4] =>', ds)[1 + i])
        terms = []
        for term in line.strip().split('+\n'):
            ps, y = term.split(')')
            q = list(map(int, re.findall('-?\\d+', ps.strip()[1:].replace(' ', '').replace('^2', '').replace('^3', ''))))
            terms.append((q, y.strip()))
        yield (i, d, terms)


def coeffs(coeff, nat=True):

    def label(c):
        return ('num ' if nat else '') + str(c)
    return '(' + ' + '.join((label(z) + ('' if not i else '*z' if i == 1 else f'*z^{i}') for i, z in enumerate(coeff) if z)).replace('+ -', '- ') + ')'


def part(c):
    title = {'u': 'ratio', 'w': 'first'}[c]
    cutoff = {'u': 4, 'w': 1}[c]
    args = '(z t : R) (a : Row R)' + (' (w : Row R) (d : R)' if c == 'u' else '')
    fn = 'local' + c.upper()
    app = fn + ' z t a' + (' w d' if c == 'u' else '')
    print(f'def {fn} [Add R] [Mul R] [NatCast R] [Pow R ℕ] {args} : ℕ → R')
    reductions = []
    terms = []
    for i, den, ps in laws(c):
        inv = pow(den, -1, 29)
        rhs = []
        fixes = [f'{(1 - inv * den) // 29}*{c} {i}']
        expr = None
        for raw, f in ps:
            norm = [v * inv % 29 for v in raw]
            lift = [(v * inv - v * inv % 29) // 29 for v in raw]
            rhs.append(coeffs(norm) + f)
            fixes.append(coeffs(lift, False) + f)
            factor = f.split('*')[-1]
            mul = {'t': 'ht', 'd': 'hd'}.get(factor, '(hw ' + factor.split(' ')[-1] + ')')
            op = mul + '.scale (' + coeffs(norm) + f.rsplit('*', 1)[0] + ')'
            expr = op if expr is None else '(' + expr + ').add (' + op + ')'
        terms.append(expr)
        print(f'  | {i} => ' + ' +\n      '.join(rhs))
        reductions.append(f'  · have he := hg.{title} {i} (by decide)\n    norm_num [{c}Div,{c}Law,{fn},num] at he ⊢\n    linear_combination {inv}*he + (' + ' +\n      '.join(fixes) + ')*hp')
    print('  | _ => num 0\n')
    print(f'set_option maxHeartbeats 2400000 in\ntheorem read_{c} [CharP K 29] {{z J t d : K}} {{a w u : Row K}}\n    (hg : LinearJet z J t d a w u) (n : ℕ) (hn : n ≤ {cutoff}) :\n    {c} n = {app} n := by\n  have hp := CharP.cast_eq_zero K 29\n  norm_num at hp\n  interval_cases n')
    print('\n'.join(reductions) + '\n')
    more = ' {D : Row K} {d : K} {W : Table K} {w : Row K}' if c == 'u' else ''
    extra = ' (hw : ∀ i, Mix v (fun j => W j i) (w i)) (hd : Mix v D d)' if c == 'u' else ''
    jd = ' (W j) (D j)' if c == 'u' else ''
    print(f'theorem mix_{c} {{v T : Row K}} {{t : K}}{more}\n    (z : K) (a : Row K) (ht : Mix v T t){extra}\n    (n : ℕ) (hn : n ≤ {cutoff}) :\n    Mix v (fun j => {fn} z (T j) a{jd} n) ({app} n) := by\n  interval_cases n')
    for term in terms:
        print('  · exact ' + term)
    print()
    rem = ' {W : Row (Elem c)} {w : Row K} {D : Elem c} {d : K}' if c == 'u' else ''
    ex = ' (hw : OnRow x W w) (hd : Rep x D d)' if c == 'u' else ''
    args = ' W D' if c == 'u' else ''
    print(f'theorem rep_{c} [CharP K 29] {{Z T : Elem c}} {{z t : K}}\n    {{A : Row (Elem c)}} {{a : Row K}}{rem}\n    (h : Sound c x) (hz : Rep x Z z) (ht : Rep x T t) (ha : OnRow x A a){ex}\n    (n : ℕ) (hn : n ≤ {cutoff}) :\n    Rep x ({fn} Z T A{args} n) ({app} n) := by')
    print('  unfold OnRow at ha' + (' hw' if c == 'u' else ''))
    print('  interval_cases n <;> simp only [' + fn + '] <;>')
    print("    with_reducible repeat' first | assumption | apply ha" + (' | apply hw' if c == 'u' else '') + ' | apply Rep.nat | apply Rep.mul | apply Rep.add | apply Rep.pow')


def create():
    print('module\n\npublic import J2.Fourteen392.Mix\n\n/-! # 两处线性局部方程在特征二十九下的系数\n\n由 tools/certificates/generate392_local.py 从 Laws.lean 生成。\n-/\n\n@[expose] public section\nnoncomputable section\nnamespace J2.Fourteen392.Place\nopen Check.Lanes.Quotient\n\nvariable {K R : Type*} [Field K] {x : K} {c : Plan}\n')
    part('w')
    print()
    part('u')
    print('\nend J2.Fourteen392.Place')
if __name__ == '__main__':
    with Path('J2/Fourteen392/LocalRows.lean').open('w') as out, redirect_stdout(out):
        create()
