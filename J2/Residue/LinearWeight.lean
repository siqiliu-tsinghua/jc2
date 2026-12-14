module

public import J2.Residue.WeightedPole

/-! # Linear combinations of weighted numerator tables -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R G H S T : Plane K} {m n i j k γ : ℕ}
    {w : Weight} {u v : ℤ}

theorem offset (h : Bound w G u) (h' : Bound w H v) (hw : w 0+v ≤ u) (c : K) :
    Bound w (G-MvPolynomial.C c*(x K*H)) u :=
  h.sub ((((bound_x K _).mul h').C_mul c).mono hw)

theorem Table.subtract_x (g : Table P (G*Q) S m (j+n) γ)
    (h : Table P (H*Q) T m (k+n) γ)
    (hh : 1+↑k*(γ:ℤ) ≤ j*(γ:ℤ)) (c : K) :
    Table P ((G-MvPolynomial.C c*(x K*H))*Q) (S-MvPolynomial.C c*(x K*T)) m (j+n) γ := by
  obtain ⟨U,hu,he⟩ := g.div
  obtain ⟨V,hv,hf⟩ := h.div
  have hl : dir 1 γ 0+↑(k+n:ℕ)*(γ:ℤ) ≤ ↑(j+n:ℕ)*(γ:ℤ) := by
    rw [dir_zero,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
    omega
  refine ⟨g.monic,g.first,?_,offset g.low h.low (by simp [axis]) _,
    offset g.numerator h.numerator hl _,U-MvPolynomial.C c*(x K*V),
    offset hu hv (by rw [sub_mul,sub_mul]; omega) _,?_⟩
  · rw [sub_mul,mul_assoc,mul_assoc]
    exact offset g.second h.second hl c
  linear_combination he - MvPolynomial.C c*x K*hf

theorem entry_offset (S T : Plane K) (i j : ℕ) (c : K) :
    entry (S-MvPolynomial.C c*(x K*T)) (i+1) j = entry S (i+1) j-c*entry T i j := by
  rw [entry_sub,entry_scale,← entry_pad T i j 1,pow_one]

theorem reindex_x (K : Type*) [Field K] (w : Weight) :
    reindex w (w 0) 1 (x K) = 1 := by
  rw [show x K = MvPolynomial.monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
  simp [wt_idx]

theorem reindex_ypow (K : Type*) [Field K] (w : Weight) (j : ℕ) :
    reindex w (j*w 1) 1 (y K^j) = y K^j := by
  rw [show y K^j = MvPolynomial.monomial (idx 0 j) 1 by rw [monomial_pair]; simp,reindex_term]
  simp [wt_idx,monomial_pair]

end J2.Residue
