module

public import J2.FourHundred.FifteenTwoSplit

/-! # A quintic with one fourfold orbit of simple zeros -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable {δ : K}

abbrev base (δ : K) : K[X] := X*(X^4-C δ)
abbrev slope (δ z : K) := 5*z^4-δ

omit [CharZero K] in
theorem Fourth.shape (h : Fourth P Q U V f L) : ∃ δ : K, δ ≠ 0 ∧ f = base δ^3 := by
  have ho := h.orbit
  have hm := h.sheet.monic
  have hL : L.Monic := by
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,one_mul,
      leadingCoeff_expand ho.pp] at hm
    exact hm
  obtain ⟨δ,hδ,he⟩ := (Opposite.masses_mem L).mp (by simp [h.masses] : 3 ∈ Opposite.masses L)
  have hd : δ ≠ 0 := by
    rintro rfl
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hδ))
  have eq : L = (X-C δ)^3 := by
    refine eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C δ).pow _) hL ?_ ?_
    · rw [← he]
      exact pow_rootMultiplicity_dvd _ _
    · rw [← Opposite.masses_total,h.masses,natDegree_pow,natDegree_X_sub_C]
      decide
  refine ⟨δ,hd,?_⟩
  rw [ho.split,eq,map_pow,map_sub,expand_X,expand_C,base,mul_pow]

omit [IsAlgClosed K] in
theorem Fourth.order (h : Fourth P Q U V f L) (hz : f.IsRoot z) :
    f.rootMultiplicity z = 3 := by
  by_cases e : z = 0
  · rw [e,h.orbit.order_zero]
  have hp := (rootMultiplicity_pos h.sheet.monic.ne_zero).mpr hz
  rw [h.orbit.order e] at hp ⊢
  have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h.orbit.ne).mpr hp,rfl⟩
  simpa [h.masses] using hm

omit [IsAlgClosed K] in
theorem roots (hd : δ ≠ 0) (hf : f = base δ^3) (hz : f.IsRoot z) :
    (z = 0 ∨ z^4 = δ) ∧ slope δ z ≠ 0 := by
  have he : z = 0 ∨ z^4 = δ := by simpa [hf,base,IsRoot,sub_eq_zero] using hz
  refine ⟨he,?_⟩
  rcases he with rfl|h
  · simpa [slope]
  · rw [slope,h,show 5*δ-δ = 4*δ by ring]
    exact mul_ne_zero (by norm_num) hd

omit [IsAlgClosed K] in
theorem translate_base (hd : δ ≠ 0) (hf : f = base δ^3) (hz : f.IsRoot z) :
    ∃ H : K[X], (base δ).comp (X+C z) = X*H ∧
      H.coeff 0 = slope δ z ∧ H.coeff 1 = 10*z^3 := by
  have he : z*(z^4-δ) = 0 := by
    rcases (roots hd hf hz).1 with rfl|h
    · exact zero_mul _
    rw [h,sub_self,mul_zero]
  refine ⟨C (slope δ z)+C (10*z^3)*X+C (10*z^2)*X^2+C (5*z)*X^3+X^4,?_,?_,?_⟩
  · rw [base,mul_comp,X_comp,sub_comp,pow_comp,X_comp,C_comp]
    have h := congrArg (C : K →+* K[X]) he
    simp only [slope,map_mul,map_sub,map_pow,map_zero,map_ofNat] at h ⊢
    linear_combination h
  all_goals
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
    norm_num

end J2.FourHundred.FifteenTwo
