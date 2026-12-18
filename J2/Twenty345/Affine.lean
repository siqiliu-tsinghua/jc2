module

public import J2.Pivot.Change

/-! # Preserving the top coefficient of a bounded polynomial in a new coordinate -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial

variable {F : Type*} [Field F] {d : F} {n : ℕ} {G : Polynomial F}

open Pivot

theorem rescale (a : F) (hd : d ≠ 0) (hg : G.natDegree ≤ n) :
    ∃ H, Scaled d a (d^n) G H ∧ H.natDegree = G.natDegree ∧ H.coeff n = G.coeff n := by
  let H := C ((d^n)⁻¹)*G.comp (affine d a)
  have hn := pow_ne_zero n hd
  have hf : Scaled d a (d^n) G H := by
    unfold H
    rw [Scaled,← mul_assoc,← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  have ht : (C a).natDegree < (C d*X).natDegree := by
    rw [natDegree_C,natDegree_C_mul_X d hd]
    decide
  have hd' : (affine d a).natDegree = 1 := by
    rw [affine,natDegree_add_eq_left_of_natDegree_lt ht,natDegree_C_mul_X d hd]
  have he : H.natDegree = G.natDegree := by
    unfold H
    rw [natDegree_C_mul (inv_ne_zero hn),natDegree_comp,hd',mul_one]
  refine ⟨H,hf,he,?_⟩
  rcases hg.eq_or_lt with h|h
  · have hl : (affine d a).leadingCoeff = d := by
      rw [affine,← coeff_natDegree,natDegree_add_eq_left_of_natDegree_lt ht,coeff_add,
        coeff_eq_zero_of_natDegree_lt ht,add_zero,coeff_natDegree,leadingCoeff_C_mul_X]
    have hc := congrArg (fun p : Polynomial F => p.leadingCoeff) (show _ = _ from hf)
    rw [leadingCoeff_comp (by omega),hl,h,leadingCoeff_mul,leadingCoeff_C] at hc
    rw [← h,coeff_natDegree,← he,coeff_natDegree]
    exact mul_left_cancel₀ hn (hc.symm.trans (mul_comm _ _))
  rw [coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < n),coeff_eq_zero_of_natDegree_lt h]

end J2.Twenty345
