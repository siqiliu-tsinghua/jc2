module

public import J2.Check.Lanes.Index

/-! # Four-variable Kronecker indices up to weighted degree twenty -/

@[expose] public section
namespace J2.Seven348.Triple.Cert
open Polynomial Check.Packed

variable {K : Type*} [Field K] {x t z y u v : K} {d e i j n : ℕ} {f g : Polynomial ℕ}

/-- The four exponent ranges use radices 21, 11, 7 and 11. -/
def weight (i : ℕ) := i%21+2*(i/21%11)+3*(i/21/11%7)+2*(i/21/11/7)
def atIndex (x t z y : K) (i : ℕ) :=
  x^(i%21)*t^(i/21%11)*z^(i/21/11%7)*y^(i/21/11/7)

theorem pair_add {w : ℕ} (hi : i%w+j%w < w) :
    (i+j)%w = i%w+j%w ∧ (i+j)/w = i/w+j/w := by
  refine ⟨(Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt hi),?_⟩
  have hh : i+j = (i%w+j%w)+w*(i/w+j/w) := by
    rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  rw [hh,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,zero_add]

theorem atIndex_add (hi : weight i ≤ d) (hj : weight j ≤ e) (he : d+e ≤ 20) :
    weight (i+j) ≤ d+e ∧ atIndex x t z y (i+j) = atIndex x t z y i*atIndex x t z y j := by
  unfold weight at hi hj
  obtain ⟨h₀,h₁⟩ := pair_add (i := i) (j := j) (w := 21) (by omega)
  obtain ⟨h₂,h₃⟩ := pair_add (i := i/21) (j := j/21) (w := 11) (by omega)
  obtain ⟨h₄,h₅⟩ := pair_add (i := i/21/11) (j := j/21/11) (w := 7) (by omega)
  unfold weight atIndex
  rw [h₀,h₁,h₂,h₃,h₄,h₅,pow_add,pow_add,pow_add,pow_add]
  exact ⟨by omega,by ring⟩

inductive Represents (x t z y : K) (d : ℕ) : Polynomial ℕ → K → Prop
  | atom (i a : ℕ) (h : weight i ≤ d) :
      Represents x t z y d (monomial i a) (a*atIndex x t z y i)
  | plus {f g : Polynomial ℕ} {u v : K} : Represents x t z y d f u → Represents x t z y d g v →
      Represents x t z y d (f+g) (u+v)

namespace Represents

theorem mono (h : Represents x t z y d f u) (he : d ≤ e) : Represents x t z y e f u := by
  induction h with
  | atom i a hi => exact .atom _ _ (hi.trans he)
  | plus _ _ h₁ h₂ => exact .plus h₁ h₂

theorem left (h : Represents x t z y e g v) (hi : weight i ≤ d) (he : d+e ≤ 20) (a : ℕ) :
    Represents x t z y (d+e) (monomial i a*g) (a*atIndex x t z y i*v) := by
  induction h with
  | atom j b hj =>
    obtain ⟨h₁,h₂⟩ := atIndex_add (x := x) (t := t) (z := z) (y := y) hi hj he
    rw [monomial_mul_monomial,mul_mul_mul_comm,← h₂,← Nat.cast_mul]
    exact .atom _ _ h₁
  | plus _ _ h₁ h₂ =>
    rw [mul_add,mul_add]
    exact .plus h₁ h₂

theorem mul (h : Represents x t z y d f u) (hg : Represents x t z y e g v) (he : d+e ≤ 20) :
    Represents x t z y (d+e) (f*g) (u*v) := by
  induction h with
  | atom i a hi => exact hg.left hi he a
  | plus _ _ h₁ h₂ =>
    rw [add_mul,add_mul]
    exact .plus h₁ h₂

theorem value_eq (h : Represents x t z y d f u) :
    (f.map (Nat.castRingHom K)).sum (fun i a => a*atIndex x t z y i) = u := by
  induction h with
  | atom i a hi =>
    rw [map_monomial,sum_monomial_index _ _ (by simp)]
    rfl
  | plus _ _ h₁ h₂ =>
    rw [Polynomial.map_add,sum_add_index _ _ _ (by simp) (by intros; rw [add_mul]),h₁,h₂]

end Represents

end J2.Seven348.Triple.Cert
