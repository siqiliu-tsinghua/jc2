module

public import J2.FiveEight.Mother
public import J2.PowerTrace.Budget

/-! # Four quadratic tests read at the original double root -/

@[expose] public section
noncomputable section
namespace J2.FiveEight
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] {P Q R U V G H : Plane K} {z J v : K}
    {f g A B : K[X]} {p q i j m n k d N : ℕ}

open scoped Classical

namespace Lowered

variable (h : Lowered P Q U V z)
include h

private theorem monic : MonicY U 35 := by
  have hu : Bound (dir 1 2) U (↑(35:ℕ)*2) := h.p
  refine ⟨hu.axis_of_level (by decide),?_⟩
  let F := (X^5*(X+C z)^2)^5
  have hd : F.natDegree = 35 := by
    unfold F
    rw [natDegree_pow,
      (monic_X_pow 5).natDegree_mul ((monic_X_add_C z).pow 2),
      natDegree_X_pow,natDegree_pow,natDegree_X_add_C]
  have hm : F.Monic := ((monic_X_pow 5).mul ((monic_X_add_C z).pow 2)).pow 5
  have he : border U = F := h.first
  rw [hu.slice_corner,he,← hd,coeff_natDegree,hm.leadingCoeff,map_one]

private theorem total (hp : 0 < p) (hi : 112*q+7 = 70*p+i) :
    AtIndex (U^p) (y K^2*V^q) (p*35) N i 0 := by
  have hp' := level_pow h.p p
  have hq : Level (dir 1 2) (y K^2*V^q) (2+q*56) := by
    apply (((bound_y K _).pow 2).mul (level_pow h.q q)).mono
    simp [dir]
    omega
  obtain ⟨W,ht⟩ := table (h.monic.pow p) (by omega) (by decide : 0 < 2) hp' hq
  refine ⟨_,_,ht.forward N,?_⟩
  by_contra hn
  have hw := ht.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_idx,dir_one,dir_zero] at hw
  omega

/-- The reverse degree bound kills the global quadratic test. At the
quintuple point the chosen index is still below the first possible one. -/
theorem test (hz : z ≠ 0) (hp : 0 < p) (hi : 112*q+7 = 70*p+i)
    (ht : 4*i+11*(p*25-1) < 11*(2+q*40))
    (hN : 11*(p*25)+11*(2+q*40) ≤ 4*N) (hn : i < N) :
    ∃ G, border G = (X+C (-z))^2 ∧ Value (P^p) (G*Q^q) (p*10) N i 0 := by
  have hg : AtIndex (U^p) (y K^2*V^q) (p*25+p*10) N i 0 := by
    rw [← mul_add]
    exact h.total hp hi
  have h₁ : border (U^p) = C 1*((X-C 0)^(p*25)*(X-C (-z))^(p*10)) := by
    rw [map_pow,h.first,map_one,one_mul,map_zero,sub_zero,map_neg,sub_neg_eq_add,
      ← pow_mul,mul_pow,← pow_mul,← pow_mul,show 5*(5*p) = p*25 by omega,
      show 2*(5*p) = p*10 by omega]
  obtain ⟨v,w,hv,hw,he⟩ := hg.split (by omega) (by omega) hn one_ne_zero
    (Ne.symm (neg_ne_zero.mpr hz)) h₁
  simp only [center,map_zero,add_zero,subst_id] at hv
  have hP : Bound (inward (↑(11:ℕ)) (↑(4:ℕ))) U (-((↑(11:ℕ):ℤ)*↑(25:ℕ))) := h.small
  have hQ : Bound (inward (↑(11:ℕ)) (↑(4:ℕ))) V (-((↑(11:ℕ):ℤ)*↑(40:ℕ))) := h.large
  have hu : v = 0 := hv.early (by omega) (by decide : 0 < 11) (by decide : 0 < 4)
    (hP.inward_power p) ((y_lead K 11 4 2).1.initial_mul (hQ.inward_power q)).1 ht hN
  rw [hu,zero_add] at he
  simp only [← he,map_pow,map_mul] at hw
  obtain ⟨G,hG,hv⟩ := h.pull (by omega : 0 < p*10) hw
  exact ⟨G,by rw [hG,center]; simp,hv⟩

end Lowered

end J2.FiveEight
