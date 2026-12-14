module

public import J2.Residue.ReadZoom
public import J2.GD.Positive.Theta

/-! # Detecting a nonzero residue from the degree of a polynomial remainder -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {R : Polynomial K} {N m : ℕ} {v : K}

/-- A residue of the leading fraction is nonzero precisely when the
reduced numerator reaches the last possible degree. -/
theorem AtIndex.detect (h : AtIndex P Q m N 0 v) (hn : 0 < N) (hm : 1 < m)
    (hd : (border P).natDegree = m) (he : border P ∣ border Q-R)
    (hr : R.natDegree < m) : v = 0 ↔ R.natDegree < m-1 := by
  obtain ⟨S,hs,hh,hu⟩ := h.read_zero hn (by omega) hd
  have hS : S.natDegree < m := by
    by_cases hz : S = 0
    · rw [hz,natDegree_zero];omega
    exact (natDegree_lt_iff_degree_lt hz).mpr hs
  have hR : R = S := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt (p := border P)
    · simpa only [sub_sub_sub_cancel_left] using dvd_sub hu he
    exact (natDegree_sub_le ..).trans_lt (by omega)
  subst S
  constructor
  · intro hv
    rw [hv,zero_mul] at hh
    exact GD.degree_drop (by omega) hh (by omega)
  intro ht
  rw [coeff_eq_zero_of_natDegree_lt ht,← hd,coeff_natDegree] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right
    (leadingCoeff_ne_zero.mpr (by intro hz;rw [hz,natDegree_zero] at hd;omega))

end J2.Residue
