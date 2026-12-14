module

public import J2.TwoFortyFive.Local
public import J2.NinetyNine.EightScale

/-! # Clock after removing all distinct factors at height seven -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive
open Polynomial

variable {K : Type*} [Field K] {H M G S f : Polynomial K} {k n : ℕ}

def reducedClock (H M G : Polynomial K) :=
  (5*derivative H*M-H*derivative M)*G-7*(H*M)*derivative G

variable [CharZero K] [IsAlgClosed K]

/-- H consists of the double roots and M of the remaining simple roots. -/
theorem reduce (h : Clock 6 7 f S 1) (hh : H.Monic) (hm : M.Monic)
    (dh : H.natDegree = k) (dm : M.natDegree+2*k = 7) (hn : k=n+1)
    (hf : f = H^2*M) (ho : ∀ z : K, f.rootMultiplicity z ≤ 2)
    (hl : ∀ z : K, M.rootMultiplicity z ≤ 1) :
    ∃ G, G.natDegree = n ∧ reducedClock H M G = 1 := by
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
  have dg : S.natDegree = k+M.natDegree+G.natDegree := by
    rw [hg,natDegree_mul hm'.ne_zero (right_ne_zero_of_mul hs),hh.natDegree_mul hm,dh]
  have df : f.natDegree = 7 := by
    rw [hf,(hh.pow _).natDegree_mul hm,natDegree_pow,dh]; omega
  have dd := h.degree (by omega) (by omega)
  refine ⟨G,by omega,?_⟩
  have he := h.eqn
  rw [hf,hg,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  rw [hf,reducedClock]
  linear_combination he

end J2.TwoFortyFive
