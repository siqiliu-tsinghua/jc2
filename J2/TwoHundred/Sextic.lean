module

public import J2.TwoHundred.Split
public import J2.GD.Positive.Simple

/-! # The squarefree even sextic forced by the (5,2) clock -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Opposite GD

variable {K : Type*} [Field K] [CharZero K] {a b c s t u v : K}
  {f T L : Polynomial K} {P Q : Plane K}

structure SixRows (a b c s t u v : K) : Prop where
  first : 4*s-6*a = 0
  second : 8*t-2*a*s-12*b = 0
  third : 12*u+2*a*t-8*b*s-18*c = 0
  fourth : 16*v+6*a*u-4*b*t-14*c*s = 0
  fifth : 10*a*v-10*c*t = 0
  sixth : 4*b*v-6*c*u = 0

theorem SixRows.solve (h : SixRows a b c s t u v) (hc : c ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ a = 8*d ∧ b = 40*d^2 ∧ c = 48*d^3 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hs : s = 3*a/2 := by linear_combination h₁/4
  subst s
  have ht : t = 3*a^2/8+3*b/2 := by linear_combination h₂/8
  subst t
  have hu : u = -a^3/16+3*a*b/4+3*c/2 := by linear_combination h₃/12
  subst u
  have hv : v = 3*(a^2-4*b)^2/128+3*a*c/4 := by linear_combination h₄/16
  subst v
  have hq : a^2-4*b ≠ 0 := by
    intro he
    apply pow_ne_zero 2 hc
    linear_combination -h₆/9 + (b*(a^2-4*b)+4*a*c)/96*he
  have h₇ : c = -a*(a^2-4*b)/16 := by
    apply mul_left_cancel₀ hq
    linear_combination 4/15*h₅
  subst c
  have h₈ : b = 5*a^2/8 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    linear_combination 32/3*h₆
  subst b
  have ha : a ≠ 0 := by rintro rfl; exact hc (by ring)
  exact ⟨a/8,by simp [ha],by ring,by ring,by ring⟩

theorem Pairs.simple (h : Pairs f) (z : K) : f.rootMultiplicity z ≤ 1 := by
  classical
  obtain ⟨L,ho,hl⟩ := h
  by_cases hz : z = 0
  · rw [hz,ho.order_zero]; decide
  rw [ho.order hz]
  by_cases hr : L.IsRoot (z^2)
  · have hm := (masses_mem L).mpr ⟨z^2,Multiset.mem_toFinset.mpr
      ((mem_roots ho.ne).mpr hr),rfl⟩
    simp [hl] at hm
    exact hm.le
  rw [rootMultiplicity_eq_zero hr]; decide

set_option maxHeartbeats 850000 in
omit [CharZero K] in
theorem six_rows (hf : f.Monic) (hd : f.natDegree = 6) (ho : Orbits f L 2 0)
    (ht : T.Monic) (hd' : T.natDegree = 9) (he : theta 3 2 f T = C c*X) :
    SixRows (f.coeff 4) (f.coeff 2) (f.coeff 0)
      (T.coeff 7) (T.coeff 5) (T.coeff 3) (T.coeff 1) := by
  have hm : f.coeff 6 = 1 := hd ▸ hf.coeff_natDegree
  have hm' : T.coeff 9 = 1 := hd' ▸ ht.coeff_natDegree
  have hf' (i : ℕ) (hi : i > 6 ∨ i%2 ≠ 0) : f.coeff i = 0 := by
    rcases hi with hi|hi
    · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
    by_contra hn
    have := ho.supported i hn
    rw [hd,Nat.ModEq] at this
    exact hi this
  have ht' (i : ℕ) (hi : i > 9) : T.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd'.trans_lt hi)
  have hr (n : ℕ) (hn : n ≠ 1) := by
    have hh := theta_sum 3 2 f T n
    rw [he,coeff_C_mul,coeff_X,ite_eq_right hn.symm,mul_zero] at hh
    exact hh.symm
  have e₁ := hr 13 (by decide)
  have e₂ := hr 11 (by decide)
  have e₃ := hr 9 (by decide)
  have e₄ := hr 7 (by decide)
  have e₅ := hr 5 (by decide)
  have e₆ := hr 3 (by decide)
  norm_num [Finset.sum_range_succ] at e₁ e₂ e₃ e₄ e₅ e₆
  simp (disch := decide) only [hf',ht',hm,hm',mul_zero,zero_mul,add_zero,
    mul_one] at e₁ e₂ e₃ e₄ e₅ e₆
  constructor
  · linear_combination e₁
  · linear_combination e₂
  · linear_combination e₃
  · linear_combination e₄
  · linear_combination e₅
  · linear_combination e₆

theorem Pairs.sextic [IsAlgClosed K] {κ₀ : K} (hp : Pairs f) (hm : f.Monic)
    (hf : f.natDegree = 6) (hs : ∃ S, Clock 5 2 f S κ₀) :
    ∃ d : K, d ≠ 0 ∧ f.coeff 4 = 8*d ∧ f.coeff 2 = 40*d^2 ∧ f.coeff 0 = 48*d^3 := by
  obtain ⟨S,hS⟩ := hs
  obtain ⟨T,hT,hd,he⟩ := hS.simple_bracket (m := 3) (n := 2) (by rw [hf]; decide) hp.simple
  obtain ⟨L,ho,_⟩ := hp
  have hd' : (unitLeading T).natDegree = 9 := by
    rw [unit_degree hT]
    rw [hf] at hd
    omega
  have he' : theta 3 2 f (unitLeading T) = C (T.leadingCoeff⁻¹*κ₀)*X := by
    rw [unitLeading,mul_comm T,theta_scale,he,map_mul,mul_assoc]
  apply (six_rows hm hf ho (unit_monic hT) hd' he').solve
  rw [coeff_zero_eq_eval_zero,ho.split,pow_zero,one_mul,expand_eval,zero_pow (by decide : 2 ≠ 0)]
  exact ho.nz

theorem Stage.sextic [IsAlgClosed K] (s : Stage P Q f) (hp : Pairs f) :
    ∃ d : K, d ≠ 0 ∧ f.coeff 4 = 8*d ∧ f.coeff 2 = 40*d^2 ∧ f.coeff 0 = 48*d^3 :=
  hp.sextic s.monic s.degree s.clock

end J2.TwoHundred
