module

public import J2.MomentOrder.Probe
public import J2.Residue.Unpad

/-! # Reconstructing a centered moment from monomial tests -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q : Plane K} {m N d i : ℕ}

/-- Vanishing of the first d+1 moments at a fixed order implies
vanishing of the d-th moment around an arbitrary new origin. -/
theorem centered_test (hm : 0 < m) (hn : 0 < N)
    (hb : (border P).Monic) (hd : (border P).natDegree = m)
    (h : ∀ j ≤ d, AtIndex P (y K^j*Q) m N i 0) (z : K) :
    AtIndex (center z P) (y K^d*center z Q) m N i 0 := by
  have hh (j : ℕ) (hj : j < d+1) : Probe P (y K^j*Q) (border P) m N i 0 := by
    obtain ⟨B,R,hr,he⟩ := h j (by omega)
    exact ⟨B,R,hr,hr.border_of_degree hn hb hd one_ne_zero (by simp),he⟩
  obtain ⟨B,R,hr,_,he⟩ := Probe.zero_poly hh (g := (X-C z)^d)
    (by rw [natDegree_pow,natDegree_X_sub_C,mul_one];omega)
  have ht := hr.shift z
  have hl : center z (vertical ((X-C z)^d)) = y K^d := by
    simp only [center,map_pow,map_sub,vertical_X,vertical_C,subst_y,subst_C,add_sub_cancel_right]
  rw [map_mul,hl] at ht
  exact ⟨_,_,ht,(shift_entry hr.low hm _ _).trans he⟩

end J2.MomentOrder
