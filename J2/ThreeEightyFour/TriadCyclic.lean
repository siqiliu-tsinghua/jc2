module

public import J2.ThreeEightyFour.TriadCorner
import J2.Twenty345.Variation.Move
import J2.GD.Flux.Transport

/-! # The two saturated cyclic rows of the original covering polynomial -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

omit [IsAlgClosed K] in
theorem saturated (h : GD.Supported 3 i f) (hd : f.natDegree ≤ j)
    (hi : X^i ∣ f) (hz : z ≠ 0) (ho : (X-C z)^n ∣ f) (he : j = i+3*n) :
    f = C (f.coeff j) * X^i * (X^3-C (z^3))^n := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨L,hl⟩ := h.orbits (by decide) hf
  have h₁ := (le_rootMultiplicity_iff hf).mpr ho
  rw [hl.order hz] at h₁
  have h₂ : i ≤ f.rootMultiplicity 0 :=
    (le_rootMultiplicity_iff hf).mpr (by simpa using hi)
  have h₃ := h₁.trans (order_le_degree _ _)
  have h₄ := hl.total
  have h₅ : L.natDegree = n := by omega
  obtain ⟨c,hc,hp⟩ := full_multiplicity hl.ne h₅
    (z := z^3) (le_antisymm ((order_le_degree _ _).trans_eq h₅) h₁)
  have hs : f = C c * X^i * (X^3-C (z^3))^n := by
    have hv := hl.split
    rw [show f.rootMultiplicity 0 = i by omega,hp,map_mul,map_pow,map_sub,expand_C,
      expand_C,expand_X] at hv
    rw [hv]
    ring
  have ha : f.coeff j = c := by
    rw [hs,mul_assoc,coeff_C_mul]
    have hm := (monic_X_pow i).mul ((monic_X_pow_sub_C (z^3) (by decide : 3 ≠ 0)).pow n)
    have hm' : (X^i * (X^3 - C (z^3))^n).natDegree = j := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero)
        (pow_ne_zero _ (monic_X_pow_sub_C _ (by decide)).ne_zero),
        natDegree_X_pow,natDegree_pow,natDegree_X_pow_sub_C,he,Nat.mul_comm]
    rw [← hm',coeff_natDegree,hm.leadingCoeff,mul_one]
  rw [ha,← hs]

omit [CharZero K] [IsAlgClosed K] in
theorem cover_row (h : Bound (mixed 8 3) P 24) (hy : Bound (axis 1) P 48)
    {k : ℕ} (hk : (k = 1 ∧ i = 4) ∨ (k = 0 ∧ i = 3))
    (hj : j = if k = 0 then 48 else 46) :
    GD.Supported 3 i (coeffX (outer 24 P) k) ∧
    (coeffX (outer 24 P) k).natDegree ≤ j ∧ X^i ∣ coeffX (outer 24 P) k := by
  have ht (m : ℕ) (hm : (coeffX (outer 24 P) k).coeff m ≠ 0) :
      i ≤ m ∧ m ≤ j ∧ m ≡ i [MOD 3] := by
    rw [coeffX_coeff] at hm
    obtain ⟨t,ht,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hm)
    obtain ⟨h₁,h₂⟩ := idx_eq_iff.mp he
    have hu := h _ ht
    have hv := hy _ ht
    rw [wt_mixed] at h₁ hu
    rw [wt_axis] at hv
    unfold Nat.ModEq
    split at hj <;> omega
  refine ⟨fun m hm => (ht m hm).2.2,natDegree_le_iff_coeff_eq_zero.mpr ?_,X_pow_dvd_iff.mpr ?_⟩
  · exact fun m hm => Classical.byContradiction fun hn => hm.not_ge (ht m hn).2.1
  exact fun m hm => Classical.byContradiction fun hn => hm.not_ge (ht m hn).1

omit [CharZero K] [IsAlgClosed K] in
theorem row_dvd (h : Bound (inward 3 2) P (-45)) (he : 3*n+2*i ≤ 47) :
    X^n ∣ coeffX P i := by
  apply X_pow_dvd_iff.mpr
  intro m hm
  rw [coeffX_coeff]
  by_contra hn
  have hu := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at hu
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem translated_orders (p : Place K) (h : Bound (inward 3 2) (p.move P) (-45)) :
    (X-C p.z)^15 ∣ coeffX P 0 ∧
    (X-C p.z)^15 ∣ coeffX P 1+derivative (coeffX P 0)*C p.e := by
  have h₁ := row_dvd (i := 0) (n := 15) h (by decide)
  have h₂ := row_dvd (i := 1) (n := 15) h (by decide)
  rw [Place.move,coeffX_zero,border_subst,shiftY] at h₁
  simp [border_center] at h₁
  rw [Place.move,Twenty345.Variation.first_shift _ _ (by decide),coeffX_center,
    border_center,derivative_comp] at h₂
  rw [X_sub_C_pow_dvd_iff,X_sub_C_pow_dvd_iff,coeffX_zero,add_comp,mul_comp,C_comp]
  exact ⟨h₁,by simpa using h₂⟩

end J2.ThreeEightyFour.Triad
