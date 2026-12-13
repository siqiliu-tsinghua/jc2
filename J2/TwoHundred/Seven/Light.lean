module

public import J2.TwoHundred.Seven.Ends

/-! # Seven low entries forced by the simple root -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial

variable {K : Type*} [Field K] {g L M N : Polynomial K}
  {P T : Plane K} {a α b c : K}

theorem low_three (f p : Polynomial K) :
    (f*p).coeff 3 = f.coeff 0*p.coeff 3+f.coeff 1*p.coeff 2+
      f.coeff 2*p.coeff 1+f.coeff 3*p.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i*p.coeff j)]
  norm_num [Finset.sum_range_succ]

structure Light (T : Plane K) (u v : K) : Prop where
  h10 : (coeffX T 1).coeff 0 = 0
  h11 : (coeffX T 1).coeff 1 = 0
  h12 : (coeffX T 1).coeff 2 = 3*u
  h20 : (coeffX T 2).coeff 0 = 0
  h21 : (coeffX T 2).coeff 1 = 3*u
  h30 : (coeffX T 3).coeff 0 = u
  h31 : (coeffX T 3).coeff 1 =
    2*(coeffX T 2).coeff 2-3*(coeffX T 1).coeff 3+4*v

theorem basis (hf : border T = C α*g^6*X^3) :
    entry T 0 3 = α*g.coeff 0^6 ∧ entry T 0 4 = 6*α*g.coeff 0^5*g.coeff 1 := by
  rw [← coeffX_coeff,← coeffX_coeff,coeffX_zero,hf,coeff_mul_X_pow' _ _ _,
    coeff_mul_X_pow' _ _ _]
  norm_num [coeff_C_mul,low_pow,low_next g 5]
  ring

variable [CharZero K]

theorem ExchangeData.light (h : ExchangeData 3 P T a g) (hf : border T = C α*g^6*X^3) :
    Light (move T) (α*g.coeff 0^6) (6*α*g.coeff 0^5*g.coeff 1) := by
  obtain ⟨u,v⟩ := basis hf
  have h01 := h.vanish (i := 0) (j := 1) (by decide)
  have h02 := h.vanish (i := 0) (j := 2) (by decide)
  have h10 := h.vanish (i := 1) (j := 0) (by decide)
  have h11 := h.vanish (i := 1) (j := 1) (by decide)
  have h12 := h.vanish (i := 1) (j := 2) (by decide)
  have h20 := h.vanish (i := 2) (j := 0) (by decide)
  have h21 := h.vanish (i := 2) (j := 1) (by decide)
  have h30 := h.vanish (i := 3) (j := 0) (by decide)
  have h31 := h.vanish (i := 3) (j := 1) (by decide)
  have r₀ := move_two T 0
  have r₁ := move_two T 1
  have r₂ := move_two T 2
  have s₀ := move_three T 0
  have s₁ := move_three T 1
  norm_num [h01,h02,h10,h11,h12,h20,h21,h30,h31,u,v] at r₀ r₁ r₂ s₀ s₁
  constructor <;> simp only [coeffX_coeff]
  · rw [move_one,h10,h01]; ring
  · rw [move_one,h11,h02]; ring
  · rw [move_one,h12,u]; push_cast; ring
  · exact r₀
  · linear_combination r₁/2
  · exact s₀
  · rw [move_one,v]
    push_cast
    linear_combination s₁/6-r₂

omit [CharZero K] in
theorem Light.extract (h : Light T (α*g.coeff 0^6) (6*α*g.coeff 0^5*g.coeff 1))
    (hb : g.coeff 0 ≠ 0) (hl : coeffX T 1 = g^5*L)
    (hm : coeffX T 2 = g^4*M) (hn : coeffX T 3 = g^3*N) :
    L.coeff 2 = 3*α*g.coeff 0 ∧ L.coeff 1 = 0 ∧ M.coeff 1 = 3*α*g.coeff 0^2 ∧
    N.coeff 1 = 2*g.coeff 0*M.coeff 2-3*g.coeff 0^2*L.coeff 3 := by
  rcases h with ⟨u,v,w,x,y,z,r⟩
  rw [hl,low_zero,low_pow] at u
  rw [hm,low_zero,low_pow] at x
  have h₀ := (mul_eq_zero.mp u).resolve_left (pow_ne_zero _ hb)
  have h₁ := (mul_eq_zero.mp x).resolve_left (pow_ne_zero _ hb)
  rw [hl,low_one,h₀,mul_zero,add_zero,low_pow] at v
  have h₂ := (mul_eq_zero.mp v).resolve_left (pow_ne_zero _ hb)
  rw [hl,low_two,h₀,h₂,mul_zero,mul_zero,add_zero,add_zero,low_pow] at w
  rw [hm,low_one,h₁,mul_zero,add_zero,low_pow] at y
  rw [hn,low_zero,low_pow] at z
  have hw : L.coeff 2 = 3*α*g.coeff 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hb)
    linear_combination w
  have hy : M.coeff 1 = 3*α*g.coeff 0^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hb)
    linear_combination y
  have hz : N.coeff 0 = α*g.coeff 0^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hb)
    linear_combination z
  refine ⟨hw,h₂,hy,?_⟩
  rw [hn,hm,hl,low_one,low_two,low_three,hz,hw,hy,h₀,h₁,h₂] at r
  simp only [low_pow,low_next g 2,low_next g 3,low_next g 4,mul_zero] at r
  push_cast at r
  apply mul_left_cancel₀ (pow_ne_zero 3 hb)
  linear_combination r

/-- After eliminating the auxiliary quotients only coefficients 0 to 3 occur. -/
structure Constraints (f p t : Polynomial K) (d c b : K) : Prop where
  p0 : p.coeff 0 = 6*d*f.coeff 0
  first : p.coeff 1 = 5*d*f.coeff 1+3*b*f.coeff 0
  t0 : t.coeff 0 = (6*c+15*d^2)*f.coeff 0
  t1 : t.coeff 1 = (5*c+10*d^2)*f.coeff 1+5*d*(p.coeff 1-5*d*f.coeff 1)
  t2 : t.coeff 2 = (4*c+6*d^2)*f.coeff 2+4*d*(p.coeff 2-4*d*f.coeff 2)+3*b^2*f.coeff 0
  t3 : t.coeff 3 = (3*c+3*d^2)*f.coeff 3+3*d*(p.coeff 3-3*d*f.coeff 3)+
    2*b*(p.coeff 2-4*d*f.coeff 2)-3*b^2*f.coeff 1

theorem ExchangeData.constraints (h : ExchangeData 3 P T a g) :
    Constraints (strip 3 T 0) (strip 3 T 1) (strip 3 T 2) (g.coeff 2) (g.coeff 1) (g.coeff 0) := by
  obtain ⟨_,hf,hs,ht⟩ := h.constants (by decide)
  obtain ⟨L,ld,hl⟩ := h.quotient (by decide : 1 ≤ 2*3)
  obtain ⟨M,md,hm⟩ := h.quotient (by decide : 2 ≤ 2*3)
  obtain ⟨N,nd,hn⟩ := h.quotient (by decide : 3 ≤ 2*3)
  have hb : g.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact h.gn
  obtain ⟨u,v,w,r⟩ := (h.light hf).extract hb hl hm hn
  obtain ⟨f₁,p₁,t₁⟩ := h.top_three (by decide) (by decide : 1 ≤ 2*3) ld hl
  obtain ⟨f₂,p₂,t₂⟩ := h.top_three (by decide) (by decide : 2 ≤ 2*3) md hm
  obtain ⟨f₃,p₃,t₃⟩ := h.top_three (by decide) (by decide : 3 ≤ 2*3) nd hn
  norm_num at p₁ p₂ p₃ t₁ t₂ t₃ ht
  constructor
  · norm_num [strip] at hs ⊢; exact hs
  · rw [f₁,p₁,u]; ring
  · rw [ht]; norm_num [strip]
  · rw [f₁,p₁,t₁,v]; ring
  · rw [f₂,p₂,t₂,w]; ring
  · rw [f₁,f₂,f₃,p₂,p₃,t₃,r]; ring

end J2.TwoHundred.Seven
