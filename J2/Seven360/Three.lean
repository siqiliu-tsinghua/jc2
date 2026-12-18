module

public import J2.Seven360.Cert.Second
public import J2.Seven360.Cert.Rank

/-! # Exclusion of three sevenfold sites in degree 360 -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K]

open Cert in
theorem Equations.false [CharP K 17] {x t u v a d b c l : K}
    (h : Equations x t u v a d b c l) : False := by
  obtain ⟨h₀,h₃,h₆⟩ := clock_values h.clock
  obtain ⟨h₉,h₁₀,h₁₁⟩ := first_values h
  obtain ⟨h₁₂,h₁₃,h₁₄⟩ := second_values h
  have hk : Known x t u v a d b c l db19 := by
    intro r hr
    simp only [db19,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₁₄
    · exact h₁₃
    · exact h₁₂
    · exact h₁₁
    · exact h₁₀
    · exact h₉
    all_goals
      simp only [r0,r4,r9] at h₀ h₃ h₆
      simp [Sat,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,h₀,h₃,h₆]
  obtain ⟨ha,hd,hb,hc,hl⟩ := Cert.rank hk
  simpa [ha,hd,hb,hc,hl] using h.nonzero

theorem three [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (g : Routed P Q H z 2 3 96 24 92 24 4 1 4 3 7 ⟨92,4,[]⟩)
    (hc : (group (GD.unitLeading (col H)) 7).card = 3) : False := by
  obtain ⟨U,V,F,N,j,t,ht,ht',h,hp,hq⟩ := cap g hc
  obtain ⟨A,hA,T,M,W,B,c,w⟩ := reduce h ht ht' hp hq
  obtain ⟨x,t,u,v,U',B',w'⟩ := normalized w
  obtain ⟨a,d,b,l,h'⟩ := w'.equations
  exact h'.false

end J2.Seven360
