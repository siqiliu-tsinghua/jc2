module

public import J2.TripleTwenty.Certificate

/-! # The clock rows forbid a pair of equal angular values -/

@[expose] public section
noncomputable section
namespace J2.TripleTwenty
open Check

variable {K : Type*} [Field K] {a b c p q u : K} {A B C D E F : K}

structure Rows (A B C u D E F : K) : Prop where
  r1 : 5*A - 4*D + u = 0
  r2 : A*D - 4*A*u + 10*B + 5*D*u - 8*E = 0
  r3 : -3*A*E + 6*B*D - 9*B*u + 15*C + 9*E*u - 12*F = 0
  r4 : 4*A*E*u - 7*A*F - 5*B*D*u + 2*B*E + 11*C*D - 14*C*u + 13*F*u = 0
  r5 : 8*A*F*u - B*E*u - 2*B*F - 10*C*D*u + 7*C*E = 0
  r6 : 3*B*F*u - 6*C*E*u + 3*C*F = 0

variable [CharZero K]

namespace Certificate

def assign (p q c u : K) : ℕ → K
  | 2 => p
  | 3 => q
  | 5 => c
  | _ => u

omit [CharZero K] in
theorem primes (p q c u : K) :
    value (assign p q c u) 2 = p ∧ value (assign p q c u) 3 = q ∧
    value (assign p q c u) 5 = c ∧ value (assign p q c u) 7 = u := by
  repeat' first | constructor | rw [value_prime _ (by decide)]

theorem rows_values (h : Rows (-p-c) (q+p*c) (-q*c) u D E F) :
    eval (assign p q c u) r0 = 0 ∧ eval (assign p q c u) r1 = 0 ∧
    eval (assign p q c u) r2 = 0 := by
  obtain ⟨hp,hq,hc,hu⟩ := primes p q c u
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hd : D = (5*(-p-c)+u)/4 := by linear_combination -h₁/4
  rw [hd] at h₂ h₃ h₄ h₅
  have he : E = (5*(-p-c)^2+10*(-p-c)*u+40*(q+p*c)+5*u^2)/32 := by
    linear_combination -h₂/8
  rw [he] at h₃ h₄ h₅ h₆
  have hf : F = (-5*(-p-c)^3+5*(-p-c)^2*u+40*(-p-c)*(q+p*c)+25*(-p-c)*u^2+
      40*(q+p*c)*u+160*(-q*c)+15*u^3)/128 := by
    linear_combination -h₃/12
  rw [hf] at h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · simp only [r0,eval,value_mul,value_pow,hp,hq,hc,hu]
    push_cast
    linear_combination 128*h₄
  · simp only [r1,eval,value_mul,value_pow,hp,hq,hc,hu]
    push_cast
    linear_combination 128*h₅
  · simp only [r2,eval,value_mul,value_pow,hp,hq,hc,hu]
    push_cast
    linear_combination 128*h₆

def repeated (a b c u : K) :=
  (a-c)*a^3*(a-u)^2+(b-c)*b^3*(b-u)^2

omit [CharZero K] in
theorem repeated_value (h : repeated a b c u = 0) :
    eval (assign (a+b) (a*b) c u) r3 = 0 := by
  obtain ⟨hp,hq,hc,hu⟩ := primes (a+b) (a*b) c u
  simp only [r3,eval,value_mul,value_pow,hp,hq,hc,hu]
  push_cast
  unfold repeated at h
  linear_combination h

theorem impossible (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Rows (-(a+b)-c) (a*b+(a+b)*c) (-(a*b)*c) u D E F)
    (hr : repeated a b c u = 0) : False := by
  obtain ⟨h₀,h₁,h₂⟩ := rows_values h
  have ht : Zeroes (assign (a+b) (a*b) c u) [r0,r1,r2,r3] := by
    intro r hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl
    · exact h₀
    · exact h₁
    · exact h₂
    exact repeated_value hr
  have hv := ht.block eliminate
  obtain ⟨_,hq,hc',_⟩ := primes (a+b) (a*b) c u
  change eval (assign (a+b) (a*b) c u) [(3^4*5^4,1)] = 0 at hv
  simp only [eval,value_mul,value_pow,hq,hc'] at hv
  simp [ha,hb,hc] at hv

end Certificate

end J2.TripleTwenty
