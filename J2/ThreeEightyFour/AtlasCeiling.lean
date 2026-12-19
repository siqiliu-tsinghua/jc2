module

public import J2.ThreeEightyFour.AtlasBlocks

/-! # The last remainder and the leading relation at degree fourteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H : K[X]} {p q m n : ℕ}

namespace Blocks

theorem origin (h : Blocks q A D L f U V H) :
    f.eval 0 = -(L.eval 0)^2 ∧ V.eval 0 = (L.eval 0)^3 ∧
    U.eval 0 = (L.eval 0)^4 ∧ H.eval 0 = (L.eval 0)^6 := by
  have ha := h.za
  have hd := h.zd
  rw [coeff_zero_eq_eval_zero,h.first,eval_add,eval_pow] at ha
  rw [coeff_zero_eq_eval_zero] at hd
  have hv := congrArg (eval 0) h.second
  norm_num [hd] at hv
  have hf : f.eval 0 = -(L.eval 0)^2 := by linear_combination ha
  have hv' : V.eval 0 = (L.eval 0)^3 := by rw [hf] at hv; linear_combination -hv
  have hu : U.eval 0 = (L.eval 0)^4 := by norm_num [h.square,hv',hf]; ring
  refine ⟨hf,hv',hu,?_⟩
  norm_num [h.next,hu,hf,hv']
  ring

theorem divides (h : Blocks q A D L f U V H) : V ∣ H^2+27*U^3 := by
  refine ⟨16*V*(9*f*U+4*V^2)+108*L*U^2,?_⟩
  rw [h.next]
  linear_combination 27*U^2*h.square

variable [CharP K p]

theorem ceiling (h : Blocks q A D L f U V H) (hp : 40 < p) :
    H.natDegree ≤ max (5*f.natDegree-4*q) (f.natDegree+2-q) := by
  by_cases nz : H = 0
  · simp [nz]
  obtain ⟨_,dv,_,du⟩ := h.sizes hp
  have hq := h.range
  have df := h.df
  have dw := h.gap
  have h4 : (4:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (scalar (K := K) (n := 4) (by decide) (by omega : 4 < p))
  have hl : H.natDegree ≤ 4*f.natDegree-2*q := by
    rw [h.next]
    compute_degree; omega
  have hh : (4*f^3-6*f*U-H).natDegree = 3*f.natDegree := by
    have h₀ : (4*f^3).natDegree = 3*f.natDegree := by
      rw [natDegree_mul h4 (pow_ne_zero 3 h.f_ne),natDegree_ofNat,natDegree_pow]; omega
    have h₁ : (6*f*U).natDegree ≤ f.natDegree+U.natDegree := by compute_degree
    rw [sub_sub,natDegree_sub_eq_left_of_natDegree_lt
      ((natDegree_add_le ..).trans_lt (by omega)),h₀]
  have hr : (4*U^3-3*f^2*U^2+256*V^2*(A^3-D^2)).natDegree ≤
      3*f.natDegree + max (5*f.natDegree-4*q) (f.natDegree+2-q) := by
    apply (natDegree_add_le ..).trans
    apply max_le
    · compute_degree; omega
    · exact natDegree_mul_le.trans (by
        have hv : (256*V^2).natDegree ≤ 2*V.natDegree := by compute_degree
        omega)
  rw [← h.identities.2.2,natDegree_mul (ne_zero_of_natDegree_gt (n := 0) (by omega)) nz,hh] at hr
  omega

theorem highest (h : Blocks 7 A D L f U V H) (hp : 40 < p) (df : f.natDegree = 6) :
    (27*U^3-32*H*V^2).natDegree ≤ 11 := by
  obtain ⟨_,dv,_,du⟩ := h.sizes hp
  have dh := h.ceiling hp
  have dw := h.gap
  have hi : (f^2*(3*U^2+4*f*H)).natDegree ≤ 19 := by
    rw [show f^2*(3*U^2+4*f*H) = 4*U^3+(6*f*U+H)*H+256*V^2*(A^3-D^2) by
      linear_combination h.identities.2.2]
    apply (natDegree_add_le ..).trans
    apply max_le
    · compute_degree; omega
    exact natDegree_mul_le.trans (by
      have hv : (256*V^2).natDegree ≤ 10 := by compute_degree; omega
      omega)
  have ht : (3*U^2+4*f*H).natDegree ≤ 7 := by
    by_cases hz : 3*U^2+4*f*H = 0
    · simp [hz]
    rw [natDegree_mul (pow_ne_zero 2 h.f_ne) hz,natDegree_pow] at hi
    omega
  rw [show 27*U^3-32*H*V^2 = 9*U*(3*U^2+4*f*H)+4*H^2 by
    linear_combination -4*H*h.next]
  exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (by
    have hu : (9*U).natDegree ≤ 4 := by compute_degree; omega
    omega)) (by compute_degree; omega))

end Blocks

end J2.ThreeEightyFour.Atlas
