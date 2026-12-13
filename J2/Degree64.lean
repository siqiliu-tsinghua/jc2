module

public import J2.Triple.Rows

/-! # Closure of the direct triple (48,64) -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K} {z μ : K}

namespace Triple

/-- Two polynomial identities handle both roots of the terminal quadratic
over any characteristic-zero field. No choice of square root is necessary. -/
theorem obstruction {a b e l M N : K} (he : e ≠ 0)
    (h₅ : 5*a^4-36*a^2*e+54*e^2 = 0) (h₄ : l*(5*a^2-16*e) = 0)
    (h₂ : N*(3*e-a^2)+l*(8*b-7*M*a) = 0) (h₀ : N*(b-M*a) ≠ 0) : False := by
  have h₁ : 5*a^2-16*e ≠ 0 := by
    intro h
    apply mul_ne_zero (by norm_num : (50:K) ≠ 0) (pow_ne_zero 2 he)
    linear_combination (5*a^2-20*e)*h - 5*h₅
  have h₃ : 3*e-a^2 ≠ 0 := by
    intro h
    apply mul_ne_zero (by norm_num : (9:K) ≠ 0) (pow_ne_zero 2 he)
    linear_combination -(5*a^2-21*e)*h - h₅
  rw [(mul_eq_zero.mp h₄).resolve_right h₁,zero_mul,add_zero] at h₂
  exact h₀ (by rw [(mul_eq_zero.mp h₂).resolve_right h₃,zero_mul])

theorem System.impossible (h : System P Q H μ) : False :=
  obstruction h.cubic h.fifth h.fourth h.second h.point

theorem Small.impossible (h : Small P Q H z μ) : False := by
  obtain ⟨U,V,hs⟩ := h.normalize
  exact hs.impossible

end Triple

variable [IsAlgClosed K]

theorem Branch.exclude_direct_triple (h : Branch P Q H z 16 3 4 12 4 4 1 4 3 3) : False := by
  obtain ⟨F,G,α,p,q,J,hp,hu⟩ := Triple.input h
  obtain ⟨U,V,h',hf,hg⟩ := hp.lower (l := 5) (by decide) hu.1
  obtain ⟨A,B,W,μ,hs⟩ := (h'.frame hf hg).small
  exact hs.impossible

theorem MinBad.sixty_five_le (h : MinBad P Q) : 65 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,F,G,T,c,hb⟩ := h.degree64 (by omega)
  exact hb.exclude_direct_triple

theorem jc2_le_64 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 64 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 65 ≤ 64 by decide) (h.sixty_five_le.trans hd)

end J2
