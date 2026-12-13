module

public import J2.OneSixtyEight.Box
public import J2.OneSixtyEight.Nonzero

/-! # The determinant is both zero and nonzero -/

@[expose] public section
namespace J2.OneSixtyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {z J : K}

namespace Seven

theorem Data.fourth (h : Data P Q R f J) : entry R 4 23 ≠ 0 := by
  obtain ⟨Z,hh,he⟩ := h.quotient
  obtain ⟨u,σ,_,t,hσ⟩ := realize h hh
  intro hz
  apply hσ.fourth
  rw [t.z.read 4 6 rfl,he,hz,mul_zero]

theorem Data.impossible (h : Data P Q R f J) : False := by
  obtain ⟨U,V,S,g,hp,hq⟩ := h.box h.fourth
  obtain ⟨Z,ha,_⟩ := g.quotient
  obtain ⟨u,σ,_,t,hσ⟩ := realize g ha
  have hn : entry Z 5 4 ≠ 0 := by
    intro hz
    exact hσ.fifth (by rw [t.z.read 5 4 rfl,hz,mul_zero])
  have hd := constraint ⟨hp,g.table.monic.bound⟩ ⟨hq,g.monicQ.bound⟩ (by rw [g.table.monic.top]; simp)
    g.equation ha.box ha.wt ha.relation hn
  apply hσ.det
  rw [t.z.read 5 4 rfl,t.z.read 6 2 rfl,t.z.read 7 0 rfl]
  linear_combination u^2*hd

end Seven

theorem exclude44 (h : Branch P Q H z 56 2 3 44 12 4 1 4 3 7) : False := by
  obtain ⟨_,_,_,_,_,hh⟩ := Seven.input h
  exact hh.impossible

end J2.OneSixtyEight
