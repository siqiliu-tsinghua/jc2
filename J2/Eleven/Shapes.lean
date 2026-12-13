module

public import J2.Eleven.Model
public import J2.Cover.Orbit

/-! # The only two possible reductions of an elevenfold corner -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K}

theorem coeff_linear (a : K) (m i : ℕ) :
    (Good.linear a ^ m).coeff i = (m.choose i : K) * a^i := by
  have h := coeff_dilate a ((1+X)^m) i
  rw [map_pow,map_add,map_one,dilate_X,coeff_one_add_X_pow] at h
  exact h

variable [CharP K 19]

theorem Next.binomial {a : K} (ha : a ≠ 0) {i j k : ℕ}
    (h : Next (Good.linear a ^ i) (Good.linear a ^ j) (Good.linear a ^ k)) :
    (2*(k+j*16).choose 19)%19 =
      ((j*15+i*3).choose 19 + j*((j-1)+k+j*15).choose 18)%19 := by
  let t := Good.linear a
  have dt : derivative t = C a := by simp [t,Good.linear]
  have he : derivative (t^j)*t^k*(t^j)^15 =
      C ((j:K)*a) * t^((j-1)+k+j*15) := by
    rw [derivative_pow,dt,← pow_mul,pow_add,pow_add,map_mul]
    ring
  unfold Next at h
  change 2*(t^k*(t^j)^16).coeff 19 = ((t^j)^15*(t^i)^3).coeff 19 +
    (derivative (t^j)*t^k*(t^j)^15).coeff 18 at h
  rw [he,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,coeff_C_mul,
    coeff_linear,coeff_linear,coeff_linear] at h
  apply (CharP.natCast_eq_natCast K 19).mp
  push_cast
  apply mul_right_cancel₀ (pow_ne_zero 19 ha)
  linear_combination h

private theorem orders_list (i j k : ℕ) (hi : i ≤ 8) (hj : j ≤ 11) (hk : k ≤ 14)
    (h₁ : 4*i%19 = 3*j%19) (h₂ : k%19 = 3*j%19) :
    (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 2 ∧ j = 9 ∧ k = 8) ∨ (i = 3 ∧ j = 4 ∧ k = 12) ∨
      (i = 6 ∧ j = 8 ∧ k = 5) ∨ (i = 7 ∧ j = 3 ∧ k = 9) := by
  interval_cases i <;> omega

theorem Model.orders (m : Model f g l) (x : K) :
    let i := f.rootMultiplicity x
    let j := g.rootMultiplicity x
    let k := l.rootMultiplicity x
    (i = 0 ∧ j = 0 ∧ k = 0) ∨ (i = 2 ∧ j = 9 ∧ k = 8) ∨ (i = 3 ∧ j = 4 ∧ k = 12) ∨
      (i = 6 ∧ j = 8 ∧ k = 5) ∨ (i = 7 ∧ j = 3 ∧ k = 9) := by
  have h19 : (19 : Polynomial K) = 0 := by exact_mod_cast (CharP.cast_eq_zero (Polynomial K) 19)
  have ha := m.first
  have hb := m.second
  rw [h19,zero_mul] at ha
  rw [h19,zero_mul,zero_add,zero_mul] at hb
  apply orders_list _ _ _ ((order_le_degree f x).trans m.df)
    ((order_le_degree g x).trans m.dg) ((order_le_degree l x).trans m.dl)
  · apply Good.orders _ _ _ (Good.ne_zero m.f0) (Good.ne_zero m.g0)
    push_cast
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ha.symm).resolve_right
      (Good.ne_zero m.l0))).resolve_left X_ne_zero)
  · have he := Good.orders 19 1 3 (Good.ne_zero m.l0) (Good.ne_zero m.g0) (by
      push_cast
      apply mul_left_cancel₀ X_ne_zero
      linear_combination hb) x
    rwa [one_mul] at he

theorem Model.shapes [IsAlgClosed K] (m : Model f g l)
    (hn : f ≠ 1 ∨ g ≠ 1 ∨ l ≠ 1) :
    ∃ a : K, a ≠ 0 ∧ ((f = Good.linear a ^ 2 ∧ g = Good.linear a ^ 9) ∨
      (f = Good.linear a ^ 7 ∧ g = Good.linear a ^ 3)) := by
  have hx : ∃ z : K, z ≠ 0 ∧ 0 < f.rootMultiplicity z := by
    rcases hn with h|h|h
    · exact get_root m.f0 h
    · obtain ⟨z,hz,ht⟩ := get_root m.g0 h
      exact ⟨z,hz,by have := m.orders z; dsimp only at this; omega⟩
    · obtain ⟨z,hz,ht⟩ := get_root m.l0 h
      exact ⟨z,hz,by have := m.orders z; dsimp only at this; omega⟩
  obtain ⟨z,hz,hx⟩ := hx
  have ho := m.orders z
  dsimp only at ho
  have hu (w : K) (hw : z ≠ w) :
      f.rootMultiplicity w = 0 ∧ g.rootMultiplicity w = 0 ∧ l.rootMultiplicity w = 0 := by
    have hw' := m.orders w
    dsimp only at hw'
    have h₁ := (Cover.two_orders (Good.ne_zero m.f0) hw).trans m.df
    have h₂ := (Cover.two_orders (Good.ne_zero m.g0) hw).trans m.dg
    have h₃ := (Cover.two_orders (Good.ne_zero m.l0) hw).trans m.dl
    omega
  have hf := single m.f0 hz (fun w hw => (hu w hw).1)
  have hg := single m.g0 hz (fun w hw => (hu w hw).2.1)
  have hl := single m.l0 hz (fun w hw => (hu w hw).2.2)
  have ha : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
  have he := m.third
  rw [hf,hg,hl] at he
  have hh := he.binomial ha
  refine ⟨_,ha,?_⟩
  rcases ho with h|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · omega
  · exact .inl ⟨by rwa [h₁] at hf,by rwa [h₂] at hg⟩
  · rw [h₁,h₂,h₃,Nat.choose_eq_descFactorial_div_factorial,
      Nat.choose_eq_descFactorial_div_factorial,Nat.choose_eq_descFactorial_div_factorial] at hh
    exact absurd hh (by decide +kernel)
  · rw [h₁,h₂,h₃,Nat.choose_eq_descFactorial_div_factorial,
      Nat.choose_eq_descFactorial_div_factorial,Nat.choose_eq_descFactorial_div_factorial] at hh
    exact absurd hh (by decide +kernel)
  · exact .inr ⟨by rwa [h₁] at hf,by rwa [h₂] at hg⟩

end J2.Eleven
