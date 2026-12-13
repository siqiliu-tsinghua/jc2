module

public import J2.Residue.RationalWeight

/-! # The contribution at zero with light complement -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q B R : Plane K}
  {m k i N E F : ℕ} {c : ℤ}

/-- A strict bound for the full complement of the origin allows its
contribution to be read without factoring the complementary polynomial. -/
theorem Piece.rational_zero (h : Piece P Q B R m N)
    (hz : (border B).rootMultiplicity 0 = k) (hk : 0 < k) (hm : k < m)
    (hi : i+2*E < N) (hj : RationalSource P Q E F c)
    (hc : c*↑(m-k:ℕ) ≤ E) (ht : ((E:ℤ)+i-F)*↑(m-k:ℕ) < E) :
    Value P Q k N i (entry R i (m-1)) := by
  have h' : Piece P Q B R (1*m) N := by simpa
  obtain ⟨_,_,V,_,_,_,_,_,hw,_,hv,he⟩ := h'.at_root (f := border B) (pow_one _).symm
    h.monic.border_monic h.monic.border_degree hz (by decide) hk hm (by omega : i < N)
  simp only [one_mul] at hw hv he
  have hh : entry V i (m-k-1) = 0 := by
    by_contra hx
    exact ht.not_ge (hw.rational_global (by omega) hi hx hj hc)
  rw [he,hh,add_zero]
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using! hv

end J2.Residue
