[[中文](README-cn.md)|[English](README.md)]

# A Lean proof of the Jacobian conjecture in two variables through degree 404

## Project overview

If a polynomial map of the plane has a nonzero constant Jacobian determinant, does it have a polynomial inverse? This project uses Lean 4 and mathlib to prove that the answer is yes over **any field of characteristic zero** when both components have total degree at most **404**.

The [proof guide](docs/lean-404.md) (in Chinese) explains how the degree ranges fit together. The [Lean entry point](J2.lean) exports the main theorem and its corollaries. The project is available under the [MIT License](LICENSE).

This project was completed with the assistance of GPT-6.X-Astra.

## Main theorems

Let $`K`$ be a field of characteristic zero and let $`P,Q\in K[X,Y]`$. Write $`\deg`$ for total degree. If

```math
\begin{gathered}
\max\{\deg P,\deg Q\}\le 404,\\[4pt]
\frac{\partial P}{\partial X}\frac{\partial Q}{\partial Y}
-\frac{\partial P}{\partial Y}\frac{\partial Q}{\partial X}
=c,\quad c\in K^\times,
\end{gathered}
```

then the map $`(X,Y)\mapsto(P,Q)`$ has a two-sided polynomial inverse. Explicitly, there exist $`U,V\in K[X,Y]`$ such that

```math
(U(P,Q),V(P,Q))=(X,Y)=(P(U,V),Q(U,V)).
```

For example, the components of $`(X+Y^{404},Y)`$ have total degrees 404 and 1. The map satisfies the degree bound, its Jacobian determinant is 1, and its inverse is $`(X-Y^{404},Y)`$.

In Lean, [`J2.JC₂ 404 K`](J2/Basic.lean) states the conclusion as bijectivity of the substitution homomorphism $`F\mapsto F(P,Q)`$. The lemma `J2.isAuto_iff_inverse` proves that this is equivalent to the two inverse identities above.

| Base field | Lean theorem |
| --- | --- |
| Any field of characteristic zero | [`J2.jc2_le_404_field`](J2/Field404.lean) |
| The complex numbers $`\mathbb{C}`$ | [`J2.jc2_le_404_complex`](J2/Field404.lean) |
| Any algebraically closed field of characteristic zero | [`J2.jc2_le_404`](J2/Degree404.lean) |

## Proof outline

We approach the Jacobian equation through **local differential algebra**. The main inspiration comes from the **Gelfand–Dickey hierarchy**, where residues of fractional powers of a differential operator give conserved densities.

We expand the constant Jacobian identity in local coordinates and compare coefficients in truncated fractional powers of polynomials. The resulting residue and moment identities constrain the possible local expansions. The proof does not rely on the global geometry of algebraic curves or their behavior at infinity.

We first rule out counterexamples over algebraically closed fields, then extend the result to every field of characteristic zero.

1. **Choose a minimal counterexample.** Minimize the larger total degree first, then the smaller one. If one degree divided the other, a [degree reduction](J2/Reduction.lean) would give a smaller counterexample.
2. **Pass from polynomials to a finite list of paths.** Along the edges of the Newton polygon, express the weighted leading forms as [powers of a common polynomial](J2/CommonPower.lean) up to scalar factors. Track how multiple roots split at each step. A [completeness theorem](J2/Path/Survivor.lean) shows that a minimal counterexample must give a path in the table for its degree range.
3. **Rule out each path.** [Truncated fractional powers, residues and moment identities](docs/lean-gd.md) impose incompatible constraints on the coefficients. For [one path](docs/lean-twentyfour396.md) with degree pair $`(297,396)`$, the proof derives three layers of equations at a root of multiplicity seven and combines degree bounds with an elimination certificate modulo 43.
4. **Combine the bounds and descend to the base field.** The proof excludes all 119 paths in degrees 390–400. The [table for degrees 401–404 is empty](J2/FourOhFour/Table.lean). Together with the earlier bounds, this shows that [the larger degree of a minimal counterexample is at least 405](J2/Degree404.lean). Finally, apply the result over an algebraic closure of $`K`$ and use [faithful flatness of field extensions](J2/BaseChange.lean) to descend bijectivity of the substitution map to $`K`$.

The Lean kernel checks that the path tables are exhaustive, verifies each exclusion and checks the computational certificates used in the proofs. Building the project requires no external enumeration or elimination programs.

## Building with Lean

Install Git and [Elan](https://lean-lang.org/install/), then run the following commands from the repository root. The first downloads precompiled mathlib files to speed up the initial build. The second builds the project.

```sh
lake exe cache get
lake build J2
```

[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml) pin Lean and mathlib to v4.35.0. [`lake-manifest.json`](lake-manifest.json) records the dependency revisions. On Linux with a systemd user manager and cgroup v2, `python3 tools/lean_memory.py --wait lake build J2` runs a serial build with [memory limits](docs/lean-memory.md).

After the build, save this example as `Example.lean` in the repository root and run `lake env lean Example.lean`.

```lean
import J2

example {K : Type*} [Field K] [CharZero K] (P Q : J2.Plane K)
    (hdeg : max P.totalDegree Q.totalDegree ≤ 404) (hJ : J2.Keller P Q) :
    J2.IsAuto P Q :=
  J2.jc2_le_404_field K P Q hdeg hJ

example : J2.JC₂ 404 ℂ := J2.jc2_le_404_complex

#print axioms J2.jc2_le_404_field
```

## Lean verification results

Run these commands from the repository root to verify two independent statements, inspect axiom dependencies and run two regression tests.

```sh
lake env lean -DautoImplicit=false Checks/Degree404.lean
lake env lean -DautoImplicit=false Checks/Field404.lean
lake env lean -DautoImplicit=false Checks/Axioms.lean
lake env lean -DautoImplicit=false Checks/GD.lean
lake env lean -DautoImplicit=false Checks/Paths.lean
```

The [verification record for 22 December 2026](docs/lean-handoff.md#复核范围和命令) covers an incremental build using the existing Lake cache and a module replay in batches.

| Check | Result |
| --- | --- |
| Build | `lake build J2` passed. |
| Independent statements | Both the [algebraically closed case](Checks/Degree404.lean) and the [general and complex cases](Checks/Field404.lean) passed. The checks state the hypotheses directly in terms of partial derivatives and total degrees, and cover both inverse identities and algebra automorphisms. |
| [Axiom dependencies](Checks/Axioms.lean) | All 1,529 declarations were checked individually. The only axioms they use are `propext`, `Classical.choice` and `Quot.sound`. |
| Regression tests | The tests for [Gelfand–Dickey criteria](Checks/GD.lean) and [path filtering](Checks/Paths.lean) both passed. |
| [Module replay](docs/lean-404.md#逐模块复核) | `leanchecker` replayed `J2.Degree404` and its in-repository dependencies in 262 batches. All 7,831 modules passed. `J2.BaseChange`, `J2.Field404` and `J2.Trace.Fiber` also passed separately. |

## References

- [Mathematical manuscript](docs/jc2d_1_404.md) ([PDF](docs/jc2d_1_404.pdf)) and [proof guides by degree](docs/lean-index.md), in Chinese.
- [From minimal counterexamples to path tables](docs/lean-paths.md) and [Gelfand–Dickey criteria](docs/lean-gd.md), in Chinese.
- [Lean Language Reference](https://lean-lang.org/doc/reference/latest/) and [Using mathlib as a dependency](https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency).

For background on the Jacobian conjecture and the Gelfand–Dickey hierarchy, see the following papers.

- O. H. Keller, [*Ganze Cremona-Transformationen*](https://link.springer.com/article/10.1007/BF01695502), *Monatshefte für Mathematik und Physik* **47** (1939), 299–306.
- H. Bass, E. H. Connell, D. Wright, [*The Jacobian conjecture: Reduction of degree and formal expansion of the inverse*](https://doi.org/10.1090/S0273-0979-1982-15032-7), *Bulletin of the American Mathematical Society* **7** (1982), 287–330.
- I. M. Gel’fand, L. A. Dikii, [*Fractional powers of operators and Hamiltonian systems*](https://doi.org/10.1007/BF01076025), *Functional Analysis and Its Applications* **10** (1976), 259–273.
