module

public import J2.Residue.TripleTests
public import J2.Residue.DoubleMoment

/-! # A reverse pole criterion for the moment tests -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z v : K}
    {m n r s D B c γ N i j a b l E F L H : ℕ}

/-- Excluding the reverse weighted poles proves vanishing for the
specified numerator, even when its border has several terms. -/
theorem vanish (h : Table P Q R m n γ) (s : Source P Q E F c) (hm : 0 < m)
    (hg : 0 < γ) (hc : γ ≤ c) (hc' : c ≤ E+F)
    (hL : E+L = m*γ) (hH : F+H = n*γ)
    (hG : Level (dir 1 γ) G j)
    (kill : ∀ z k, WeightedPole (invert γ m P) (invert γ j G) L
      (↑((j+1)*γ:ℕ)+(F:ℤ)-E-i) z k → False) (N : ℕ) :
    ∃ S, Piece P (G*Q) P S m N ∧ entry S i (m-1) = 0 := by
  obtain ⟨S,t⟩ := table h.monic hm hg h.first (n := j+n) (Q := G*Q)
    (by rw [Nat.cast_add,add_mul]; exact hG.mul h.second)
  refine ⟨_,t.forward N,?_⟩
  by_contra hr
  have hb := t.numerator _ (MvPolynomial.mem_support_iff.mpr hr)
  rw [wt_idx,dir_zero,dir_one,mul_one] at hb
  have hu : i+(m-1)*γ ≤ (j+n)*γ := by exact_mod_cast hb
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hu
  have hj := h.source s (by omega) hL hH
  have hv := t.reverse (u+2*L+1)
  have hp : invert γ (j+n) (G*Q) = invert γ j G*invert γ n Q := by
    unfold invert
    rw [Nat.cast_add,add_mul]
    exact hG.reindex_mul h.second 1
  rw [hp] at hv
  obtain ⟨z,k,hw⟩ := hv.weighted_pole hm (Nat.lt_succ_self _)
    ((t.reverse_entry (i := i) (u := u) (by omega)).trans_ne hr) hj (by omega)
  have he : (L:ℤ)+u-H = ↑((j+1)*γ:ℕ)+(F:ℤ)-E-i := by
    rw [add_mul,one_mul]
    rw [add_mul,Nat.sub_mul,one_mul] at hu
    have := Nat.le_mul_of_pos_left γ hm
    omega
  rw [he] at hw
  exact kill z k hw

/-- A numerator of height j can be chosen freely, as long as its border
is the requested monomial. Its full reverse enters the pole estimate. -/
theorem test (h : Table P Q R m n γ) (s : Source P Q E F c) (hm : 0 < m)
    (hg : 0 < γ) (hc : γ ≤ c) (hc' : c ≤ E+F)
    (hL : E+L = m*γ) (hH : F+H = n*γ)
    (hG : Level (dir 1 γ) G j) (h₀ : border G = X^j)
    (kill : ∀ z k, WeightedPole (invert γ m P) (invert γ j G) L
      (↑((j+1)*γ:ℕ)+(F:ℤ)-E-i) z k → False) (N : ℕ) :
    Test P Q m N i j := by
  obtain ⟨S,t,he⟩ := vanish h s hm hg hc hc' hL hH hG kill N
  exact ⟨G,0,by simp [h₀],fun _ => rfl,_,S,t,he⟩

theorem low (h : Table P Q R m n γ) (s : Source P Q E F c) (hm : 0 < m)
    (hg : 0 < γ) (hc : γ ≤ c) (hc' : c ≤ E+F) (hL : E+L = m*γ) (hH : F+H = n*γ)
    (hj : (j+1)*γ+F < E+i ∨ ((j+1)*γ+F ≤ E+i ∧ 0 < L)) (N : ℕ) :
    Test P Q m N i j := by
  refine test h s hm hg hc hc' hL hH ((bound_y K _).pow j) (by simp) ?_ N
  intro z k hv
  have hp := hv.pos
  have hw := hv.weight
  rcases hj with hj|⟨hj,hj'⟩
  · exact (mul_neg_of_neg_of_pos (by omega : ↑((j+1)*γ:ℕ)+(F:ℤ)-E-i < 0)
      (Int.natCast_pos.mpr hp)).not_ge ((Int.natCast_nonneg _).trans hw)
  exact (Int.natCast_pos.mpr hj').not_ge (hw.trans
    (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)))

end J2.DoubleTests
