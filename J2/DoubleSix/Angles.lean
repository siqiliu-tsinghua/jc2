module

public import J2.TwoForty.Twins.Simple
public import J2.ThreeCycle.Simple
public import J2.GD.Positive.Normalize

/-! # Detecting the linear and cubic numerators on terminal pairs -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}

/-- Nonvanishing at the first possible index of a weighted odd power. -/
def Visible (K : Type*) [Field K] (k b p : ℕ) : Prop :=
  ∀ {A B R : K[X]} {J : K}, EndForm 2 3 k b A B 1 J → J ≠ 0 →
    R.degree < ↑(2*k:ℕ) → R.coeff (2*k-1) = 0 → A ∣ B^p-R → False

variable [CharZero K]

theorem first : Visible K 1 1 1 := by
  intro A B R J h hn hr he hd
  rw [pow_one] at hd
  exact TwoForty.Twins.simple h hn (one_ne_zero : (1:K) ≠ 0) hr he
    (by rw [map_one,one_mul]; exact hd)

theorem third : Visible K 1 2 3 := by
  intro A B R J h hn hr he hd
  have hz : A ≠ 0 := fun e => by have := h.da; rw [e,natDegree_zero] at this; contradiction
  have ht := degree_mod_lt B hz
  rw [degree_eq_natDegree hz,h.da] at ht
  let v := (B%A).coeff 1
  have ha : (B%A).coeff 1 = v*A.coeff 2 := by
    erw [h.leadA]
    simp [v]
  have hj : 2*A*derivative B-3*derivative A*B = C (2*(J/2)) := by
    rw [mul_div_cancel₀ _ (two_ne_zero' K)]
    simpa only [Nat.cast_ofNat] using h.eqn
  obtain ⟨h₁,h₂⟩ := ThreeCycle.simple h.da h.db
    (h.first 1 (by decide) (by decide)) (h.second 0 (by decide) (by decide))
    (h.second 2 (by decide) (by decide)) hj (by simpa using ht) ha
    ⟨B/A,by linear_combination -(EuclideanDomain.mod_add_div B A)⟩
    hr (w := 0) (by rw [zero_mul]; exact he) hd
  have hv : v = 0 := by simpa [hn] using h₂.symm
  erw [h.leadB] at h₁
  simp [hv] at h₁
  exact div_ne_zero hn (two_ne_zero' K) h₁.symm

theorem triple : Visible K 3 2 1 := by
  intro A B R J h hn hr he hd
  rw [pow_one] at hd
  have hx := h.triple (v := 0) one_ne_zero hn hr (by rw [zero_mul]; exact he) hd
  simp [hn] at hx

open GD in
omit [CharZero K] in
theorem Visible.raw (h : Visible K k q p) (hk : 0 < k)
    (ha : A.natDegree = 2*k) (hb : B.natDegree = 3*k)
    (h₁ : ∀ j ≤ 2*k, ¬ q ∣ 2*k-j → A.coeff j = 0)
    (h₂ : ∀ j ≤ 3*k, ¬ q ∣ 3*k-j → B.coeff j = 0)
    (hj : 2*A*derivative B-3*derivative A*B = C J) (hn : J ≠ 0)
    (hr : T.degree < ↑(2*k:ℕ)) (he : T.coeff (2*k-1) = 0) (hd : A ∣ B^p-T) : False := by
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; omega
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; omega
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₃ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hA)
  have h₄ : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hB)
  have hf : EndForm 2 3 k q (unitLeading A) (unitLeading B) 1 (J*a*b) := by
    refine ⟨(unit_degree hA).trans ha,(unit_degree hB).trans hb,?_,?_,?_,?_,?_⟩
    · simpa only [one_pow,unit_degree hA,ha] using (unit_monic hA).coeff_natDegree
    · simpa only [one_pow,unit_degree hB,hb] using (unit_monic hB).coeff_natDegree
    · intro j hj h
      rw [unitLeading,coeff_mul_C,h₁ j hj h,zero_mul]
    · intro j hj h
      rw [unitLeading,coeff_mul_C,h₂ j hj h,zero_mul]
    change 2*(A*C a)*derivative (B*C b)-3*derivative (A*C a)*(B*C b) = _
    rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
    linear_combination C a*C b*hj
  refine h (R := T*C (b^p)) hf (by simp [hn,h₃,h₄])
    (by rwa [degree_mul_C (pow_ne_zero _ h₄)]) (by rw [coeff_mul_C,he,zero_mul]) ?_
  obtain ⟨W,hW⟩ := hd
  have hu : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₃,map_one]
  refine ⟨C a⁻¹*W*C (b^p),?_⟩
  change (B*C b)^p - T*C (b^p) = A*C a*(C a⁻¹*W*C (b^p))
  rw [mul_pow,← map_pow]
  linear_combination C (b^p)*hW - A*W*C (b^p)*hu

end J2.DoubleSix
