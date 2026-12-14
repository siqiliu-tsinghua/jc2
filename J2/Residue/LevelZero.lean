module

public import J2.Residue.ScaleZero
public import J2.Residue.Gap

/-! # Vanishing above the level of a polynomial remainder -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {m n i N γ : ℕ}

/-- The coefficient above the weighted degree of the remainder vanishes.
The leading coefficient of the denominator need not be one. -/
theorem above_level (hp : Level (dir 1 γ) P m) (hq : Level (dir 1 γ) Q n)
    (hn : border P ≠ 0) (hd : (border P).natDegree = m) (hm : 0 < m) (hg : 0 < γ)
    (hi : n*γ < i+(m-1)*γ) : AtIndex P Q m N i 0 := by
  obtain ⟨a,R,ha,t⟩ := scaled_table hp hq hn hd hm hg
  have hv : AtIndex (C a*P) Q m N i 0 := by
    refine ⟨_,R,t.forward N,?_⟩
    by_contra hh
    have he := t.numerator _ (mem_support_iff.mpr hh)
    rw [wt_dir,idx_left,idx_right,mul_one] at he
    exact hi.not_ge (by exact_mod_cast he)
  simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
    using hv.scale_zero (inv_ne_zero ha) 1

end J2.Residue
