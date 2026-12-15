module

public import J2.DoubleSeven.Match
public import J2.DoubleSeven.Norms

/-! # Classification of vanishing determinants over any residue field at 5189 -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular

variable {K L : Type*} [Field K] [Field L] {i j : Fin 5}
local instance : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩

variable [CharP K 5189] {z : K} {b : Bool}

theorem sample_zero (hz : z^3 = 1) (h : (sample i j b z).test = 0) :
    i = j ∧ z = 1 := by
  let φ : Fp →+* K := ZMod.castHom (dvd_refl 5189) K
  have he : (z-1)*(z^2+z+1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp he with h₁|h₂
  · obtain rfl := sub_eq_zero.mp h₁
    refine ⟨by_contra fun hn => simple i j b hn (φ.injective ?_),rfl⟩
    rw [Frame.test_map,sample_map,map_one,h,map_zero]
  · apply False.elim
    apply both i j b
    apply Third.norm_zero φ φ.injective h₂
    rw [Frame.test_map,sample_map,Third.lift_apply]
    simpa [omega] using h

theorem sample_eq (hz : z^3 = 1) :
    sample i j b z = system ((seed i).r:K) (seed i).s (seed j).r (seed j).s
      (ratio i j z) (ratio i j z*scale i j b K) := by
  have h₀ := (matched (K := K) i).2.2.2.2.2.2.1
  have h₁ := (matched (K := K) j).2.2.2.2.2.2.1
  have hh : ratio i j z*inverse i j z = 1 := by
    have hg := (transition (K := K) i j).2.2.1
    rw [show ratio i j z*inverse i j z = ratio i j (1:K)*inverse i j 1*z^3 by
          unfold ratio inverse; ring,hg,hz,one_mul]
  unfold sample system
  rw [inv_eq_of_mul_eq_one_right hh,inv_eq_of_mul_eq_one_right h₀,inv_eq_of_mul_eq_one_right h₁]

theorem classify {h k : K} (hh : h^3 = ratio i j (1:K)^3)
    (hk : k^2 = (h*scale i j false K)^2)
    (he : (system ((seed i).r:K) (seed i).s (seed j).r (seed j).s h k).test = 0) :
    i = j ∧ h = -1 := by
  have hr := left_ne_zero_of_mul_eq_one ((transition (K := K) i j).2.2.1)
  let z := h/ratio i j (1:K)
  have hz : z^3 = 1 := by unfold z; rw [div_pow,hh,div_self (pow_ne_zero _ hr)]
  have hs : ratio i j z = h := by
    rw [show ratio i j z = ratio i j (1:K)*z by simp [ratio]]
    exact mul_div_cancel₀ _ hr
  obtain ⟨b,hb⟩ : ∃ b, k = h*scale i j b K := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk with h₀|h₁
    · exact ⟨false,h₀⟩
    · exact ⟨true,by simpa [scale] using h₁⟩
  have hw : (sample i j b z).test = 0 := by rw [sample_eq hz,hs,← hb,he]
  obtain ⟨rfl,ht⟩ := sample_zero hz hw
  rw [ht] at hs
  exact ⟨rfl,hs.symm.trans (matched i).2.2.2.2.2.2.2⟩

end Extra

end J2.DoubleSeven
