module

public import J2.SexticClock.Basis

/-! # Four coefficients for the sextic and five for its companion -/

@[expose] public section
noncomputable section
namespace J2.SexticClock
open Polynomial DoubleSeven LightEight

variable {K : Type*} [Field K] {A B L M P Q T f₀ : K[X]}
    {x a b c d e f g h u v w r s t j z : K} {n : ℕ}
open TwoTwentyEight hiding Twin

def sextic (x a b c : K) :=
  1+C x*span K+span K^2*(C a+C b*span K+V K*C c)

def septic (d e f g h : K) :=
  V K+V K*C f*span K+span K^2*(C d+C e*span K+V K*(C g+C h*span K))

variable [CharZero K]

theorem Normal.sextic_form (o : Normal x A B) : ∃ a b c, A = sextic x a b c := by
  have hd : (1+C x*span K).natDegree ≤ 4+2 := by
    compute_degree
    all_goals have := span_degree (K := K); omega
  obtain ⟨L,hl,he⟩ := peel o.da hd (by simp [o.zero,span]) (by simp [o.one,span])
    (by norm_num [derivative_mul,o.left,derivative_span,V])
    (by norm_num [derivative_mul,o.right,derivative_span,V])
  obtain ⟨a,b,c,rfl⟩ := degree_two hl
  exact ⟨a,b,c,he⟩

theorem Normal.septic_form (o : Normal x A B) : ∃ d e f g h, B = septic d e f g h := by
  let f := (derivative B).eval 0-2
  have hd : (V K+V K*C f*span K).natDegree ≤ 4+3 := by
    unfold V
    compute_degree
    all_goals have := span_degree (K := K); omega
  obtain ⟨h₀,h₁,he⟩ := o.ends
  obtain ⟨L,hl,hb⟩ := peel o.db hd (by norm_num [h₀,V,span]) (by norm_num [h₁,V,span])
    (by norm_num [f,derivative_mul,derivative_V,derivative_span,V,span])
    (by norm_num [f,he,derivative_mul,derivative_V,derivative_span,V,span])
  obtain ⟨d,e,g,h,rfl⟩ := degree_three hl
  exact ⟨d,e,f,g,h,hb⟩

theorem Normal.form (o : Normal x A B) :
    ∃ a b c d e f g h, clock (sextic x a b c) (septic d e f g h) = 17 := by
  obtain ⟨a,b,c,ha⟩ := o.sextic_form
  obtain ⟨d,e,f,g,h,hb⟩ := o.septic_form
  exact ⟨a,b,c,d,e,f,g,h,by rw [← ha,← hb,o.equation]⟩

end J2.SexticClock
