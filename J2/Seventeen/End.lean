module

public import J2.Seventeen.Outside.Diagonal

/-! # Exclusion of the seventeenfold column at degree 234 -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD

variable {K : Type*} [Field K] {P Q R : Plane K} {H f g s : K[X]} {u J : K}
    {m γ d i j k : ℕ}

variable [CharZero K] [IsAlgClosed K] (h : Column 21 4 P Q R H J)
include h

theorem Column.at_position (hp : Position 21 P) : False := by
  obtain ⟨f,g,s,a⟩ := h.marked.site
  obtain ⟨M,t⟩ := h.moments (by decide)
  apply h.exclude a t
  rcases hp with hp|⟨r,ho⟩|⟨r,ho⟩|r|⟨r,ho⟩|⟨r,ho⟩|⟨hx,_⟩|⟨hx,_⟩
  · exact PairOrFlat.short (a := 3) (b := 10) (.inr (h.boundary t (.inl rfl) hp)) hp (by decide)
  · exact r.diagonal h ho t
  · exact (r.half (.inl rfl) h t ho ((h.values t).below a)).short r.level (by decide)
  · exact PairOrFlat.short (.inr (h.third t (.inl rfl) r)) r.level (by decide)
  · exact PairOrFlat.short (.inr (h.thirds (.inl rfl) t ((h.values t).nonzero a).1 r ho))
      r.level (by decide)
  · exact PairOrFlat.short (.inr (h.fifth t (.inl rfl) r ho)) r.level (by decide)
  · contradiction
  contradiction

theorem Column.impossible : False := by
  obtain ⟨_,_,_,g,hp⟩ := h.lower (.inl rfl) (by decide : 1 ≤ 4) le_rfl h.table.first
  obtain ⟨_,_,_,r,hr⟩ := g.position (.inl rfl) (by decide) hp
  exact r.at_position hr

end J2.Seventeen
