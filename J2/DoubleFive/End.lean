module

public import J2.DoubleFive.Rational
public import J2.DoubleFive.Sextic
public import J2.Path.Witness

/-! # Excluding the two sixfold roots with the normalized quadratic expansion -/

@[expose] public section
noncomputable section
namespace J2.DoubleFive

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z a b d j : K}

theorem impossible (h : ChartPair P Q a b d j) : False := by
  obtain ⟨_,_,hf⟩ := h.realized
  obtain ⟨_,he,hs⟩ := Code.normalized hf
  rcases hs with h₀|h₁|h₃|⟨hd,hc⟩
  · exact Code.rational0 he h₀
  · exact Code.rational1 he h₁
  · exact Code.rational3 he h₃
  exact Code.generic he hd hc

theorem branch (g : Branch P Q H z 56 5 6 42 14 7 2 14 5 6) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,hi⟩ := input g
  obtain ⟨_,_,_,_,hr⟩ := make hi
  obtain ⟨_,_,_,_,_,_,hc⟩ := hr.chart
  exact impossible hc

theorem exclude (g : Routed P Q H z 5 6 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩) : False :=
  branch g.toBranch

end J2.DoubleFive
