module

public import J2.Triple364.Width
public import J2.Triple364.Grid

/-! # Two short coefficient identities for the lifted quintic -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}

theorem Folded.coeff (h : Folded P 5) (a : K) (hi : 10 + j = 5*i) :
    C a * coeffX P i = X^j * slice (MvPolynomial.C a*lift5 5 P) i := by
  ext k
  rw [coeff_C_mul,coeffX_coeff,coeff_X_pow_mul']
  split
  · rw [slice_coeff,entry_scale,lift5_entry h.tilt (j := k) (by omega)]
  have he : entry P i k = 0 := by
    by_contra hn
    have := h.tilt _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  rw [he,mul_zero]

def quadratic (P : Plane K) := 5*slice P 3-2*slice P 4^2
def cubic (P : Plane K) := 25*slice P 2-15*slice P 4*slice P 3+4*slice P 4^3

theorem Folded.short [CharZero K] (h : Folded P 5)
    (ht : Table (MvPolynomial.C u*lift5 5 P) 5) :
    (quadratic (MvPolynomial.C u*lift5 5 P)).natDegree ≤ 4 ∧
    (cubic (MvPolynomial.C u*lift5 5 P)).natDegree ≤ 6 := by
  let E := MvPolynomial.C u*lift5 5 P
  have h₅ := h.coeff u (i := 5) (j := 15) rfl
  have h₄ := h.coeff u (i := 4) (j := 10) rfl
  have h₃ := h.coeff u (i := 3) (j := 5) rfl
  have h₂ := h.coeff u (i := 2) (j := 0) rfl
  rw [ht.monic.top,mul_one] at h₅
  have hs : X^20 * quadratic E = C (u^2)*second P := by
    rw [map_pow,second,show C u ^ 2 * (5*coeffX P 5*coeffX P 3-2*coeffX P 4^2) =
      5*(C u*coeffX P 5)*(C u*coeffX P 3)-2*(C u*coeffX P 4)^2 by ring,h₅,h₄,h₃]
    unfold quadratic E
    ring
  have he : X^30 * cubic E = C (u^3)*third P := by
    rw [map_pow,third,show C u ^ 3 * (25*coeffX P 5^2*coeffX P 2-
      15*coeffX P 5*coeffX P 4*coeffX P 3+4*coeffX P 4^3) =
      25*(C u*coeffX P 5)^2*(C u*coeffX P 2)-
      15*(C u*coeffX P 5)*(C u*coeffX P 4)*(C u*coeffX P 3)+
      4*(C u*coeffX P 4)^3 by ring,h₅,h₄,h₃,h₂]
    unfold cubic E
    ring
  obtain ⟨h₂,h₃⟩ := h.width
  constructor
  · by_cases hz : quadratic E = 0
    · change (quadratic E).natDegree ≤ 4
      rw [hz,natDegree_zero]; decide
    have hd := (congrArg natDegree hs).trans_le ((natDegree_C_mul_le ..).trans h₂)
    rw [natDegree_X_pow_mul _ hz] at hd
    change (quadratic E).natDegree ≤ 4
    omega
  by_cases hz : cubic E = 0
  · change (cubic E).natDegree ≤ 6
    rw [hz,natDegree_zero]; decide
  have hd := (congrArg natDegree he).trans_le ((natDegree_C_mul_le ..).trans h₃)
  rw [natDegree_X_pow_mul _ hz] at hd
  change (cubic E).natDegree ≤ 6
  omega

end J2.Triple364
