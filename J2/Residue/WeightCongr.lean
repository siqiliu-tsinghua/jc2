module

public import J2.Residue.Prepare
public import J2.Residue.Unpad

/-! # Multipliers at the first surviving residue index -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q G H B D R S : Plane K} {m i N : ℕ} {c : K}

/-- Once the preceding index vanishes with every polynomial multiplier,
the next weighted residue depends only on the multiplier at x = 0. -/
theorem Piece.weight_congr (h : Piece P (G*Q) B R m N) (g : Piece P (H*Q) D S m N)
    (hm : 0 < m) (hi : i+1 < N) (hp : (border P).Monic) (hd : (border P).natDegree = m)
    (hB : border B = border P) (hD : border D = border P)
    (he : border G = Polynomial.C c * border H)
    (hz : ∀ T B' R', Piece P (T*Q) B' R' m N → entry R' i (m-1) = 0) :
    entry R (i+1) (m-1) = c*entry S (i+1) (m-1) := by
  obtain ⟨T,hT⟩ := x_dvd (P := G-C c*H) (by rw [map_sub,map_mul,border_C,he,sub_self])
  obtain ⟨B',V,Z,hb,hb',hv,hp'⟩ := prepare hp hd hm (by omega : 0 < N)
  have hc : IsCoprime (border B') (border V) := ⟨0,1,by simp [hv]⟩
  obtain ⟨L,A,E,hl,hL⟩ := prepare_num hb hv hm (H*Q) N
  obtain ⟨W,F,U,hw,hW⟩ := prepare_num hb hv hm (T*Q) N
  have h₀ := hz T B' W ⟨hb,hw,V,F,Z,U,hc,hp',hW⟩
  have h₁ : Piece P (H*Q) B' L m N := ⟨hb,hl,V,A,Z,E,hc,hp',hL⟩
  have h₂ : Piece P (G*Q) B' (C c*L+x K^1*W) m N := by
    refine ⟨hb,(hl.C_mul c).add (low_pad hw 1),V,C c*A+x K*F,Z,C c*E+x K*U,hc,hp',?_⟩
    rw [pow_one]
    linear_combination Q*hT + C c*hL + x K*hW
  have h₃ := x_dvd_entry (h.unique h₂ (hB.trans hb'.symm)) hi (m-1)
  have h₄ := x_dvd_entry (g.unique h₁ (hD.trans hb'.symm)) hi (m-1)
  rw [entry_sub,sub_eq_zero] at h₃ h₄
  rw [h₃,h₄,entry_add,entry_scale,entry_pad,h₀,add_zero]

end J2.Residue
