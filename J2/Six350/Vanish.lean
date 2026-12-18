module

public import J2.Six350.Profile
public import J2.Residue.Two
public import J2.Residue.Isolate

/-! # Isolating the swapped trace at the sextuple point -/

@[expose] public section
noncomputable section
namespace J2.Six350
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f : K[X]} {J w t : K}

/-- Both light points have order two. Their traces vanish strictly below the
index `r*10*n-70+5`, leaving the full coefficient at the heavy point. -/
theorem isolate {r i n : ℕ} (h : Data r 7 10 4 10 6 P Q R f J)
    (p : TwoHundred.Positions f w t) (hi : 70+i ≤ r*10*n+4) (ht : i+2*70 < 500)
    (he : AtIndex Q (P^n) 70 500 i 0) :
    Value (center w Q) ((center w P)^n) 42 500 i 0 := by
  obtain ⟨B,T,hT,he⟩ := he
  have hl : ((70:ℤ)+i-↑(r*10*n:ℕ))*14 < 70 := by omega
  have hb := hT.border_of_degree (by decide) (h.monic.pow 7)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.second])
  have hv := hT.isolate_power (i := i) hb h.monic h.degree
    (by decide) (by decide) ht p.nd p.pos p.total (h.source.swap.power n)
    (by intro z hz; simp at hz; rcases hz with rfl|rfl
        · rw [p.origin]; exact ⟨by decide,hl⟩
        · rw [p.light]; exact ⟨by decide,hl⟩)
  rw [p.heavy,map_pow] at hv
  exact he ▸ hv

theorem sextuple {r i j : ℕ}
    (hr : r = 3 ∧ i = 22 ∧ j = 104 ∨ r = 5 ∧ i = 82 ∧ j = 404)
    (h : Data r 7 10 4 10 6 P Q R f J) (p : TwoHundred.Positions f w t) :
    Value (center w Q) ((center w P)^3) 42 500 i 0 := by
  obtain ⟨S,hs⟩ := exchange h
  apply isolate h p (by omega) (by omega)
  exact hs.power_vanish (p := 3) (i := i) (j := j)
    (G := 350) (H := 50*r) (c := 4) (by decide) (by decide) h.source.swap
    (by zify; omega) rfl (by omega) (by decide)
    (by omega) (by push_cast; omega) 500

end J2.Six350
