module

public import J2.Residue.Select

/-! # Isolating a centre with other heavy points on the same side -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q B R : Plane K}
    {a b m n k N i : ℕ} {v z : K}

/-- Below the first possible weight the local remainder contributes zero. -/
theorem Value.before (h : Value P Q m N i v) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hi : b*i+a*(m-1) < a*n) (ht : a*m+a*n ≤ b*N) : v = 0 := by
  obtain ⟨B,R,hw,he,hr⟩ := h
  have hh := hw.zoom hm he ha hb hp ht
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hh
  rw [← hr,← entry_zoom _ hb]
  exact hh.cancel hi (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _)

variable [IsAlgClosed K]

/-- Isolate one point by testing the actual local values at all other roots.
The latter may include heavy points that require their own first slope. -/
theorem Piece.select_local (h : Piece P Q B R m N)
    (hz : (border B).rootMultiplicity z = k) (hk : 0 < k) (hm : k < m) (hi : i < N)
    (hs : ∀ (t : K) (l : ℕ) (w : K), t ≠ z → 0 < l →
      (border P).rootMultiplicity t = l → Value (center t P) (center t Q) l N i w → w = 0) :
    Value (center z P) (center z Q) k N i (entry R i (m-1)) := by
  have h' : Piece P Q B R (1*m) N := by simpa
  obtain ⟨g,U,V,v,hg,_,hn,hf,hw,hU,hv,he⟩ := h'.at_root (f := border B) (pow_one _).symm
    h.monic.border_monic h.monic.border_degree hz (by decide) hk hm hi
  simp only [one_mul,pow_one] at hw hU hv he
  have hh : entry V i (m-k-1) = 0 := by
    by_contra hx
    obtain ⟨t,l,W,T,hl,_,ha,ht,hW,hT,h₀⟩ := hw.local_pole (by omega) hi hx
    rw [hU] at ha
    have hne : t ≠ z := by
      rintro rfl
      rw [rootMultiplicity_eq_zero hn] at ha
      omega
    exact h₀ (hs t l _ hne hl ht ⟨_,_,hW,hT,rfl⟩)
  rwa [he,hh,add_zero]

end J2.Residue
