module

public import J2.Seventeen.Proportions
public import J2.Poles.Angle

/-! # Finite readings of a marked seventeenfold root -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q B R : Plane K} {H : K[X]} {J : K}
    {m N i : ℕ}

/-- Reduce a polynomial weight against the same finite monic piece. -/
theorem Residue.Piece.multiply (p : Piece P Q B R m N) (hm : 0 < m) (W : Plane K) :
    ∃ S, Piece P (W*Q) B S m N := by
  obtain ⟨V,L,Z,T,hc,hp,hq⟩ := p.data
  obtain ⟨d,hd⟩ := bound_exists (W*R) (axis 1)
  obtain ⟨U,_,hu⟩ := p.monic.divide hm hd
  exact ⟨_,p.monic,hu,V,W*L+U*V,Z,W*T,hc,hp,by linear_combination W*hq⟩

namespace Seventeen

variable [CharZero K] [IsAlgClosed K]
    (h : Marked m P Q H J) (p : Piece P Q B R (2*m) 100) (hb : border B = border P)
include h p hb

theorem Marked.values : ∃ M, Values P Q M := by
  choose W hw using (fun j : ℕ => p.multiply (by have := h.multiple; omega) (y K^j))
  exact ⟨fun i j => entry (W j) i (2*m-1),fun _ hi j => h.value (hw j) hb hi⟩

theorem Marked.initial (hi : i ≤ 6) : entry R i (2*m-1) = 0 ↔ i < 6 := by
  obtain ⟨f,g,s,a⟩ := h.site
  have hv := h.value (j := 0) (by simpa using p : Piece P (y K^0*Q) B R (2*m) 100) hb
    (show i ≤ 8 by omega)
  rcases hi.eq_or_lt with rfl|hl
  · obtain ⟨M,t⟩ := h.values p hb
    rw [hv.unique (t 6 (by decide) 0) (by decide)]
    exact iff_of_false (t.nonzero a).1 (by decide)
  rw [pow_zero,one_mul] at hv
  exact iff_of_true (hv.early (by decide) (by decide : 0 < 1) (by decide : 0 < 3)
    a.p (n := 51) a.q (by omega) (by decide)) hl

end Seventeen

end J2
