module

public import J2.Seven348.Triple.Cert.Second
public import J2.Seven348.Triple.Cert.Rank

/-! # Excluding the three sevenfold sites in degree 348 -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K]

open Cert in
theorem Equations.false [CharP K 17] {x t u v a d b c : K}
    (h : Equations x t u v a d b c) : False := by
  obtain ⟨h₀,h₃,h₆⟩ := clock_values h.clock
  obtain ⟨h₉,h₁₀,h₁₁⟩ := first_values h
  obtain ⟨h₁₂,h₁₃,h₁₄⟩ := second_values h
  have hk : Known x t u v a d b c db14 := by
    intro r hr
    simp only [db14,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₁₄
    · exact h₁₃
    · exact h₁₂
    · exact h₁₁
    · exact h₁₀
    · exact h₉
    all_goals
      simp only [r0,r3,r6] at h₀ h₃ h₆
      simp [Sat,r0,r1,r2,r3,r4,r5,r6,r7,r8,h₀,h₃,h₆]
  obtain ⟨ha,hd,hb,hc⟩ := Cert.rank hk
  simpa [ha,hd,hb,hc] using h.nonzero

theorem impossible [CharZero K] [IsAlgClosed K] {P Q R : Plane K} {f : K[X]} {J r : K}
    (h : Triple P Q R f J r) : False := by
  obtain ⟨A,hA,T,M,U,B,c,w⟩ := reduce h
  obtain ⟨x,t,u,v,U',B',w'⟩ := normalized w
  obtain ⟨a,d,b,h'⟩ := w'.equations
  exact h'.false

end J2.Seven348.Triple
