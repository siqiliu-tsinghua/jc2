module

public import J2.TwoTwentyEight.Site

/-! # Non-cancellation for every pair of sevenfold angles -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Check Good IsLocalRing

namespace Angular

def distinct (n : ℕ) (i j : Fin 5) : Prop :=
  (-((mark i).p7:ZMod 5189)*(mark i).q10)^n * (4276*(mark j).z)^17 ≠
    ((mark j).p7*(mark j).q10*(4276:ZMod 5189)^5)^n * (mark i).z^17

theorem distinct_all : ∀ i j, distinct 4 i j ∧ distinct 5 i j := by
  unfold distinct
  decide +kernel

variable {K : Type*} [Field K] {u v a b x y d e m : K} {n : ℕ}

theorem eliminate (hd : d ≠ 0) (he : e ≠ 0)
    (hc : a*d^17 = b*e^17) (hx : d^n*x = e^n*y) :
    a^n*y^17 = b^n*x^17 := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (17*n) hd) (pow_ne_zero (n*17) he))
  calc
    _ = (a*d^17)^n * (e^n*y)^17 := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul]; ring
    _ = (b*e^17)^n * (d^n*x)^17 := by rw [hc,hx]
    _ = _ := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 17]; ring

theorem unequal {A : ValuationSubring K} [CharP (ResidueField A) 5189]
    {σ τ : ℕ → K} {i j : Fin 5} (hs : Read A σ i) (ht : Read A τ j)
    (hu : Red A u 4276) (hn : n = 4 ∨ n = 5) :
    (-value σ 101*value σ 197)^n * (u*value τ 257)^17 ≠
      (value τ 101*value τ 197*u^5)^n * value σ 257^17 := by
  have hz : distinct n i j := by
    rcases hn with rfl | rfl
    · exact (distinct_all i j).1
    exact (distinct_all i j).2
  let : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩
  let φ := ZMod.castHom (dvd_refl 5189) (ResidueField A)
  unfold distinct at hz
  have hf := φ.injective.ne hz
  simp only [map_mul,map_pow,map_neg,map_natCast,map_ofNat] at hf
  intro he
  have h₁ := (((hs.p7.neg.mul hs.q10).pow n).mul ((hu.mul ht.z).pow 17))
  have h₂ := ((((ht.p7.mul ht.q10).mul (hu.pow 5)).pow n).mul (hs.z.pow 17))
  rw [he] at h₁
  exact hf (h₁.unique h₂)

end Angular

variable {K : Type*} [Field K] {P Q Z : Plane K} {m J d s : K} {σ : ℕ → K} {U V W : Plane K} {e u : K} {τ : ℕ → K} {n : ℕ}

theorem Calibrated.nonzero [CharZero K] {A : ValuationSubring K} [CharP (ResidueField A) 5189]
    (h : Calibrated P Z (-m) J d σ) (g : Calibrated U W (m*u) J e τ)
    (hm : m ≠ 0) (hu : Red A u 4276) (hn : n = 4 ∨ n = 5) :
    d^n*value σ 257 ≠ e^n*(u*value τ 257) := by
  obtain ⟨i,hi⟩ := Angular.marks A h.frame h.same
  obtain ⟨j,hj⟩ := Angular.marks A g.frame g.same
  intro he
  apply Angular.unequal hi hj hu hn
  apply Angular.eliminate h.dn g.dn _ he
  apply mul_left_cancel₀ (pow_ne_zero 5 hm)
  linear_combination h.constant - g.constant

end J2.TwoTwentyEight
