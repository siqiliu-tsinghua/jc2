module

public import J2.TwoForty.Triple.Finish
public import J2.TwoForty.Triple.Weight
public import J2.TwoForty.Triple.Four
public import J2.TwoForty.Triple.Detect

/-! # Closing the first degree-240 track -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H L : Plane K}
    {z a J : K} {l : ℕ} {f : Polynomial K}

namespace First

theorem Frame.impossible (h : Frame P Q a J f) : False := by
  rcases h.alternatives with ha | ⟨U,V,H,path,g,t,u,s,hz,L,ho,hl⟩
  · exact h.no_triple ha
  obtain ⟨z,α,_,rfl,rfl⟩ := Shifts.short path h.away (grid_one _) t (by decide)
  let R := Polynomial.X*(Polynomial.X-Polynomial.C (-a))
  have hf : base a = (Polynomial.X-Polynomial.C a)^1*R := by
    rw [base,pow_one,mul_comm Polynomial.X,mul_assoc]
  have hn : R.eval a ≠ 0 := by simp [R,h.nz]
  obtain ⟨_,ht⟩ := fourfold g t u s hz ho hl (pow_ne_zero 4 hn)
    (by rw [path.border_eq.1,← pow_mul]; exact centered_top h.left.first hf)
    (by rw [path.border_eq.2,← pow_mul]; exact centered_top h.right.first hf)
    h.jn (path.keep (h.equation_at a))
  obtain ⟨_,o,b,h₀⟩ := h.point
  obtain ⟨G,_,tg,hg,h₁,h₂⟩ := weight_eight h.nz o b z α
  apply detected t ht h₁ h₂
  intro c d e
  have hw := (h.corrected_zero tg h₀ hg c d e).slide (by decide) z α
  simpa only [corrected,Residue.slide,map_mul,map_pow,map_sub,subst_C,subst_x] using hw

end First

/-- The three equal clusters above a fourfold mother with one triple root. -/
theorem first (h : Branch P Q H z 60 3 4 12 4 4 1 4 3 3)
    (s : PositiveSide P Q L 3 4 60 48 12 12 4 9 2 l 12 7) : False := by
  obtain ⟨_,_,_,_,g⟩ := First.input h s
  exact g.impossible

end J2.TwoForty
