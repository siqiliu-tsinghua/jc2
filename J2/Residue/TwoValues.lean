module

public import J2.Residue.Select

/-! # Opposite residues with a residual factor of bounded multiplicities -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B R : Plane K} {f : Polynomial K} {z w : K} {m r k i N E F : ℕ} {c : ℤ}

/-- Once all other roots fail the weight test, a zero entry forces
opposite values at the two marked points. -/
theorem Piece.opposing_of_bounds (h : Piece P Q B R (r*m) N) (hb : border B = f^r)
    (hf : f.Monic) (hd : f.natDegree = m) (hz : f.rootMultiplicity z = k)
    (hw : f.rootMultiplicity w = k) (hne : z ≠ w)
    (hs : ∀ t, t ≠ z → t ≠ w → 0 < f.rootMultiplicity t →
      c*↑(r*f.rootMultiplicity t:ℕ) ≤ E ∧ ((E:ℤ)+i-F)*↑(r*f.rootMultiplicity t:ℕ) < E)
    (hr : 0 < r) (hk : 0 < k) (hm : k+k < m) (hi : i+2*E < N)
    (hj : Source P Q E F c)
    (he : entry R i (r*m-1) = 0) :
    ∃ v : K, Value (center z P) (center z Q) (r*k) N i v ∧
      Value (center w P) (center w Q) (r*k) N i (-v) := by
  obtain ⟨g,U,V,u,hg,_,hn,h₀,hU,h₁,hv,h₂⟩ :=
    h.at_root hb hf hd hw hr hk (by omega) (by omega : i < N)
  have ho (t : K) (ht : t ≠ w) : f.rootMultiplicity t = g.rootMultiplicity t := by
    rw [h₀,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hg.ne_zero),
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr ht]),zero_add]
  have hu : (border U).rootMultiplicity z = r*k := by
    rw [h₁,order_pow hg.ne_zero,← ho z hne,hz]
  have hv' := hU.select hu (Nat.mul_pos hr hk) (Nat.mul_lt_mul_of_pos_left (by omega) hr)
    hi hj (by
      intro t ht' hpos
      rw [h₁,order_pow hg.ne_zero] at hpos ⊢
      have h₃ := Nat.pos_of_mul_pos_left hpos
      have hh : t ≠ w := by rintro rfl; rw [rootMultiplicity_eq_zero hn] at h₃; omega
      rw [← ho t hh] at h₃ ⊢
      exact hs t ht' hh h₃)
  rw [eq_neg_of_add_eq_zero_left (h₂.symm.trans he)] at hv
  exact ⟨_,hv',hv⟩

theorem Piece.opposing (h : Piece P Q B R (r*m) N) (hb : border B = f^r)
    (hf : f.Monic) (hd : f.natDegree = m) (hz : f.rootMultiplicity z = k)
    (hw : f.rootMultiplicity w = k) (hne : z ≠ w)
    (hs : ∀ t, t ≠ z → t ≠ w → f.rootMultiplicity t ≤ 1)
    (hr : 0 < r) (hk : 0 < k) (hm : k+k < m) (hi : i+2*E < N)
    (hj : Source P Q E F c) (hc : c*r ≤ E) (ht : ((E:ℤ)+i-F)*r < E)
    (he : entry R i (r*m-1) = 0) :
    ∃ v : K, Value (center z P) (center z Q) (r*k) N i v ∧
      Value (center w P) (center w Q) (r*k) N i (-v) := by
  refine h.opposing_of_bounds hb hf hd hz hw hne ?_ hr hk hm hi hj he
  intro t ht' hw' hp
  have := hs t ht' hw'
  rw [show f.rootMultiplicity t = 1 by omega,mul_one]
  exact ⟨hc,ht⟩

end J2.Residue
