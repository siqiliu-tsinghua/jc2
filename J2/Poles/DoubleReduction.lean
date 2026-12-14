module

public import J2.NinetyNine.EightScale

/-! # Reduction of the clock for two multiplicities -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {H M S f : Polynomial K}
    {m n : ℕ}

/-- Remove the distinct factors of a clock with only double and simple roots. -/
theorem Clock.double_reduction (h : Clock m n f S 1) (hh : H.Monic) (hm : M.Monic)
    (ht : 1 < H.natDegree+M.natDegree) (hf : f = H^2*M)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 2) (hl : ∀ z : K, M.rootMultiplicity z ≤ 1) :
    ∃ G, S = H*M*G ∧ m*f.natDegree = n*(H.natDegree+M.natDegree+G.natDegree) ∧
      (((m:Polynomial K)*2-n)*derivative H*M+(m-n:Polynomial K)*H*derivative M)*G
        - n*(H*M)*derivative G = 1 := by
  have hm' := hh.mul hm
  have hv : H*M ∣ S := by
    apply NinetyNine.Eight.dvd_orders hm'.ne_zero
    intro z
    have hz := ho z
    have h₀ := hl z
    have he : f.rootMultiplicity z = 2*H.rootMultiplicity z+M.rootMultiplicity z := by
      rw [hf,rootMultiplicity_mul ((hh.pow 2).mul hm).ne_zero,order_pow hh.ne_zero]
    rw [rootMultiplicity_mul hm'.ne_zero]
    by_cases hx : 0 < f.rootMultiplicity z
    · have hy := (rootMultiplicity_pos h.nz).mp hx
      have := (rootMultiplicity_pos h.nonzero).mpr (h.at_root hy).1
      omega
    omega
  obtain ⟨G,hg⟩ := hv
  have hs := h.nonzero
  rw [hg] at hs
  have dg : S.natDegree = H.natDegree+M.natDegree+G.natDegree := by
    rw [hg,natDegree_mul hm'.ne_zero (right_ne_zero_of_mul hs),hh.natDegree_mul hm]
  refine ⟨G,hg,?_,?_⟩
  · rw [← dg]
    apply h.degree _ (by omega)
    rw [hf,(hh.pow _).natDegree_mul hm,natDegree_pow]
    omega
  have he := h.eqn
  rw [hf,hg,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  rw [hf]
  linear_combination he

end J2
