module

public import J2.ThreeNinetyOne.Eleven.Signal
public import J2.Residue.ReadTangent

/-! # The first two rows of the scaled test -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Residue
open MvPolynomial hiding X

variable {K : Type*} [Field K] [CharZero K]
    {P Q R S T : Plane K} {a b c d e s β J u v : K} {m n i j k t : ℕ}

open Polynomial hiding C

theorem probe (hm : 6*(c+s) = -β) :
    ∃ W : Plane K, zoom 1 2 (test a b c d e s-C (c*s)) = x K*W ∧
      border W = Polynomial.C (β/6)*X ∧ coeffX W 1 = X^2+Polynomial.C (s*b+c*e) := by
  let U := C a*x K^2+C b
  let V := C d*x K^2+C e
  let Z := C (s*a+c*d)*x K-y K*(U+V)+x K*U*V
  let W₀ := Polynomial.C (-(s+c))*X
  let W₁ := X^2+Polynomial.C (s*b+c*e)
  let W := x K^0*vertical W₀+x K^1*vertical W₁
  refine ⟨W+x K^2*Z,?_,?_,?_⟩
  · simp [zoom,test,arc,W,W₀,W₁,Z,U,V]
    ring
  · have hh : -(s+c) = β/6 := by linear_combination -hm/6
    simp [W,W₀,hh]
  · rw [coeffX_first_pad (Q:=W) (Z:=Z) (N:=2) rfl (by decide)]
    simp only [W,coeffX_add,coeffX_x_vertical]
    simp [W₁]

end J2.ThreeNinetyOne.Eleven
