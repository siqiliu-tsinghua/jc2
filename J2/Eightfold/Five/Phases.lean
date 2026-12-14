module

public import J2.Eightfold.AngleLaw
public import J2.Good.Horner

/-! # The six possible endpoint ratios in characteristic 37 -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother.Five
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {z u : K}

theorem carry {t : ResidueField A} (h : Angle.Opposite z 1) (hr : Red A z t) :
    Angle.Opposite t 1 := by
  obtain ⟨v,rfl,rfl⟩ := hr
  have he : (v^2+1)*(343*(v^2-1)^2+400*v^2) = 0 := by
    apply A.subtype_injective
    simp only [map_mul,map_pow,map_add,map_sub,map_one,map_zero,map_ofNat]
    simpa [Angle.Opposite] using h
  simpa [Angle.Opposite,map_ofNat] using congrArg (residue A) he

theorem in_ring (A : ValuationSubring K) [CharP (ResidueField A) 37]
    (h : Angle.Opposite z 1) : z ∈ A := by
  by_contra hn
  have hz : z ≠ 0 := by intro hh; exact hn (hh.symm ▸ A.zero_mem)
  have hg : Angle.Opposite z⁻¹ 1 := by
    apply Angle.Opposite.scale (z := z) _ hz
    rw [mul_inv_cancel₀ hz,mul_one]
    unfold Angle.Opposite at *
    linear_combination h
  have hv := carry hg (Red.reciprocal hn)
  have hp : (343 : ResidueField A) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 37]; decide
  exact hp (by simpa [Angle.Opposite] using hv)

theorem pair [CharP K 37] (h : Angle.Opposite z 1) (hu : z*u = 1) :
    (z = 6 ∧ u = 31) ∨
    (z = 10 ∧ u = 26) ∨
    (z = 11 ∧ u = 27) ∨
    (z = 26 ∧ u = 10) ∨
    (z = 27 ∧ u = 11) ∨
    (z = 31 ∧ u = 6) := by
  have hp : (37 : K) = 0 := CharP.cast_eq_zero K 37
  have hn : z ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have hr : z = 6 ∨ z = 10 ∨ z = 11 ∨ z = 26 ∨ z = 27 ∨ z = 31 := by
    unfold Angle.Opposite at h
    rcases mul_eq_zero.mp h with h|h
    · have he : (z-6)*(z+6) = 0 := by linear_combination h-hp
      rcases mul_eq_zero.mp he with ht|ht
      · exact .inl (sub_eq_zero.mp ht)
      exact .inr (.inr (.inr (.inr (.inr (by linear_combination ht-hp)))))
    have he : 343*((z-10)*(z+10)*((z-11)*(z+11))) = 0 := by
      linear_combination h+(-2041*z^2+112161)*hp
    have hm : (343:K) ≠ 0 := by
      rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 37]; decide
    have hf := (mul_eq_zero.mp he).resolve_left hm
    simp only [mul_eq_zero,sub_eq_zero] at hf
    rcases hf with (hf|hf)|(hf|hf)
    · exact .inr (.inl hf)
    · exact .inr (.inr (.inr (.inr (.inl (by linear_combination hf-hp)))))
    · exact .inr (.inr (.inl hf))
    exact .inr (.inr (.inr (.inl (by linear_combination hf-hp))))
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · left; refine ⟨rfl,mul_left_cancel₀ hn ?_⟩
    linear_combination hu-5*hp
  · right; left; refine ⟨rfl,mul_left_cancel₀ hn ?_⟩
    linear_combination hu-7*hp
  · right; right; left; refine ⟨rfl,mul_left_cancel₀ hn ?_⟩
    linear_combination hu-8*hp
  · right; right; right; left; refine ⟨rfl,mul_left_cancel₀ hn ?_⟩
    linear_combination hu-7*hp
  · right; right; right; right; left; refine ⟨rfl,mul_left_cancel₀ hn ?_⟩
    linear_combination hu-8*hp
  · right; right; right; right; right; refine ⟨rfl,mul_left_cancel₀ hn ?_⟩
    linear_combination hu-5*hp

end J2.Eightfold.Mother.Five
