module

public import J2.DoubleSeven.Coordinates

/-! # Physical values and common observables of the quartic at zero and one -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] {N A F G H : K[X]} {ε z d b a u w m J : K}
    {n R S α β γ t v l r : K} {P Q Z : Plane K}

open TwoTwentyEight

open Check (value)

structure Angle (p ν R S : K) : Prop where
  data : ∃ σ : ℕ → K, OneSixtyEight.Seven.Frame σ ∧ value σ 257 = value σ 263 ∧
    p = value σ 257 ∧ ν = value σ 101*value σ 197 ∧
    p*R = value σ 269 ∧ p*S = value σ 271

/-- A normalized observation at one endpoint. The ratio x is the value
of the linear polynomial at the other endpoint divided by its value m
here. The scalar y is shared by both endpoints of the quartic. -/
def Sample (x m ε J c y : K) : Prop :=
  ∃ p ν R S α β γ t w a b : K, Angle p ν R S ∧
    S = 2*R*α-α^2 ∧ System R S (1-x) α β γ t w a b ∧
    ε*J*c^8*p^5 = m^13*ν*(R-α)^8 ∧
    m*y*(R-α) = c*(γ-6*β+12*α)

def testValue (A : K[X]) (z ε : K) :=
  (derivative (derivative A)).eval z-6*ε*(derivative A).eval z+12*A.eval z

theorem quartic_test [CharZero K] (ha : A.natDegree ≤ 4) :
    testValue A 0 (-1) = testValue A 1 1 := by
  rw [A.as_sum_range_C_mul_X_pow' (n := 5) (by omega)]
  norm_num [Finset.sum_range_succ,testValue,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem slope_at (hn : N.natDegree ≤ 1) (e : EndPoint z ε) (hm : N.eval z ≠ 0) :
    (derivative N).eval z = ε*N.eval z*(1-N.eval (1-z)/N.eval z) ∧
      (derivative (derivative N)).eval z = 0 := by
  constructor
  · field_simp
    rw [N.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Finset.sum_range_succ,derivative_mul]
  rw [N.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
  simp [Finset.sum_range_succ,derivative_mul]

variable {p ν c : K} {σ : ℕ → K}

theorem physical (h : Centre Z N A c) (e : EndPoint z ε)
    (t : Calibrated P (MvPolynomial.C ε*center z Z) (ε*u) J d σ) :
    d*entry (center z Z) 4 6 = entry (center z Z) 5 4 ∧
    N.eval z = u*d^5*value σ 257 ∧
    ((A*N+C c).eval z = u*d^6*value σ 269) ∧
    (A^2*N+2*C c*A).eval z = u*d^7*value σ 271 := by
  have ht (i j : ℕ) (he : 2*i+1*j = 14) :
      entry (center z Z) i j = u*d^i*value σ (Check.label (32+i)) := by
    have he' := t.quotient i j he
    rw [entry_scale] at he'
    apply mul_left_cancel₀ (show ε ≠ 0 by intro he; have := e.sq; simp [he] at this)
    linear_combination he'
  have h₄ : entry (center z Z) 4 6 = u*d^4*value σ 257 := ht 4 6 rfl
  have h₅ : entry (center z Z) 5 4 = u*d^5*value σ 257 := by
    rw [t.same]; exact ht 5 4 rfl
  have h₆ : entry (center z Z) 6 2 = u*d^6*value σ 269 := ht 6 2 rfl
  have h₇ : entry (center z Z) 7 0 = u*d^7*value σ 271 := ht 7 0 rfl
  refine ⟨by rw [h₄,h₅]; ring,?_⟩
  have hv : coeffX Z 7 = span K^0*(A^2*N+2*C c*A) := by rw [pow_zero,one_mul,h.seventh]
  rw [e.value h.fifth,show ε^4=1 by rw [show 4=2*2 from rfl,pow_mul,sq ε,e.sq,one_pow],one_mul] at h₅
  rw [e.value h.sixth,sq,e.sq,one_mul] at h₆
  rw [e.value hv,pow_zero,one_mul] at h₇
  exact ⟨h₅,h₆,h₇⟩

end J2.DoubleSeven
