module

public import J2.Local.Diagonal
public import J2.Coefficients.Plane

/-! # Divisibility conditions on every positive diagonal -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {m l i j : ℕ} {P : Plane K} {d : K}

def diagonalRow (m l : ℕ) (P : Plane K) :=
  ∑ i ∈ Finset.range (m+1), C (entry P (m-i) (i+l)) * X^i

theorem diagonal_coeff (m l i : ℕ) (P : Plane K) :
    (diagonalRow m l P).coeff i = if i ≤ m then entry P (m-i) (i+l) else 0 := by
  simp [diagonalRow,finsetSum_coeff]

theorem diagonal_support (h : Bound (axis 0) P m)
    (hi : (faceCol (dir 1 1) (↑(m+l:ℕ)) P).coeff i ≠ 0) :
    l ≤ i ∧ i ≤ m+l := by
  obtain ⟨v,hv,he⟩ := profile_hit (i := 1) hi
  obtain ⟨hs,hw⟩ := mem_face_iff.mp hv
  have hh := h v hs
  rw [wt_axis] at hh
  rw [wt_dir] at hw
  omega

theorem diagonal_eq (h : Bound (axis 0) P m) (l : ℕ) :
    faceCol (dir 1 1) (↑(m+l:ℕ)) P = X^l * diagonalRow m l P := by
  ext j
  by_cases hj : l ≤ j
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm l i,coeff_X_pow_mul,diagonal_coeff]
    split
    next hi =>
      have he : wt (dir 1 1) (idx (m-i) (i+l)) = (↑(m+l:ℕ)) := by
        rw [wt_dir,idx_left,idx_right]; omega
      have hh := profile_coeff (homogeneous_face _ _ P)
        (by decide : (1:Fin 2) ≠ 0) (by decide : dir 1 1 0 ≠ 0) he
      rw [idx_right,coeff_face,ite_eq_left he] at hh
      exact hh
    next hi => by_contra hn; have := diagonal_support h hn; omega
  rw [X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)]
  by_contra hn
  have := diagonal_support h hn
  omega

namespace Rim

theorem translated (h : Rim m P d) (l : ℕ) : X^l ∣ (diagonalRow m l P).comp (X+C d) := by
  by_cases hd : d = 0
  · rw [hd,map_zero,add_zero,comp_X]
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [diagonal_coeff]
    split
    · by_contra hn
      have hh := h.same hd _ (MvPolynomial.mem_support_iff.mpr hn)
      rw [wt_dir,idx_left,idx_right] at hh
      omega
    · rfl
  have hh := diagonal_eq h.other l
  rw [faceCol_tilt,diagonal_eq h.width,mul_comp,pow_comp,X_comp] at hh
  have hc : IsCoprime (X:Polynomial K) (X+C d) := by
    refine ⟨-C d⁻¹,C d⁻¹,?_⟩
    have hn := congrArg (C : K →+* Polynomial K) (inv_mul_cancel₀ hd)
    rw [map_mul,map_one] at hn
    linear_combination hn
  exact (hc.pow (m := l) (n := l)).dvd_of_dvd_mul_left ⟨_,hh⟩

theorem moment (h : Rim m P d) (hj : j < l) :
    (∑ i ∈ Finset.range (m+1), entry P (m-i) (i+l) * (d^(i-j) * (i.choose j:K))) = 0 := by
  have hh := X_pow_dvd_iff.mp (h.translated l) j hj
  simp only [diagonalRow,sum_comp,mul_comp,C_comp,pow_comp,X_comp,
    finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow] at hh
  exact hh

end Rim
end J2
