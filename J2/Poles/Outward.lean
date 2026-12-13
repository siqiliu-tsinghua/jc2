module

public import J2.Poles.Face
public import J2.Local.Outward

/-! # Divisibility of the right-hand face orders beyond slope zero -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q : Plane K} {f : Polynomial K} {J z : K} {r s D c B : ℕ}

structure RightOrders (P : Plane K) (m E : ℕ) : Prop where
  ep : 0 < E
  vertex : idx 0 m ∈ P.support
  orders : ∀ ⦃w : Weight⦄ ⦃a : ℤ⦄, 0 < w 0 → w 0*E < a → Top w P a →
    ∀ z : K, E ∣ (faceCol w a P).rootMultiplicity z

theorem Face.outward (h : Face r s D c B P Q f J) (hc : 0 < c) (hg : D.Coprime c) (hl : D < B)
    (hz : 0 < f.rootMultiplicity z) (hu : f.rootMultiplicity z < B) :
    Outward P (↑(r*D:ℕ)) Q (↑(s*D:ℕ)) (↑(s*D:ℕ)) ∧ RightOrders P (r*B) (r*D) := by
  have h₁ : 0 < r := Nat.lt_trans (by decide) h.left
  have hn := pow_ne_zero r h.monic.ne_zero
  have he := Nat.mul_pos h₁ h.dp
  have ht : Tall P (↑(r*D:ℕ)) c (f^r) := by
    refine ⟨by exact_mod_cast he,by exact_mod_cast hc,layer_border h.first hn _,
      not_full_of_order hn (z := z) ?_ ?_,?_⟩
    · rw [order_pow h.monic.ne_zero]; exact Nat.mul_pos h₁ hz
    · rw [order_pow h.monic.ne_zero,natDegree_pow,h.degree]; exact Nat.mul_lt_mul_of_pos_left hu h₁
    · rw [natDegree_pow,h.degree]
      exact_mod_cast (Nat.mul_lt_mul_of_pos_left hl h₁).trans_le (Nat.le_mul_of_pos_left _ hc)
  obtain ⟨hguide,horder⟩ := ht.right_orders (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn (by rw [Nat.cast_sub h.bound,add_mul,Nat.cast_add]) h.equation
  refine ⟨hguide,he,?_,?_⟩
  · apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,h.first,← h.degree,← natDegree_pow,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  intro w A hw ha hp a
  obtain ⟨h₂,h₃⟩ := horder hw ha hp a
  rw [← Nat.cast_mul,Int.natCast_dvd_natCast] at h₂ h₃
  let k := (faceCol w A P).rootMultiplicity a
  have h₄ : r ∣ s*k := by
    apply (mul_dvd_mul_iff_right h.dp.ne').mp
    rwa [mul_right_comm s]
  obtain ⟨l,hk⟩ := h.coprime.dvd_of_dvd_mul_left h₄
  change r*D ∣ c*k at h₃
  rw [hk,mul_left_comm] at h₃
  change r*D ∣ k
  rw [hk]
  exact Nat.mul_dvd_mul_left _ (hg.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left h₁.ne').mp h₃))

end J2.Poles
