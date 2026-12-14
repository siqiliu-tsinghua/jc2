module

public import J2.Seventeen.Model
public import J2.Cover.Orbit

/-! # Excluding constant ratios by the first divided row -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {f g l A B : Polynomial K}

omit [CharP K 7] in
theorem linear_coeff (a : K) (m i : ℕ) :
    (linear a^m).coeff i = m.choose i * a^i := by
  have he : linear a^m = Good.dilate a ((1+X)^m) := by simp [linear]
  rw [he,coeff_dilate,coeff_one_add_X_pow]

theorem no_constant {a : K} {i b j n : ℕ} (ha : a ≠ 0) (hi : 0 < i) (ht : i ≤ 11)
    (hj : j ≤ 6) (h₁ : 3*i = j+7*b) (h₂ : 3*i = 2*n)
    (hc : 2*(linear a^i).coeff 7 =
      ((linear a^i).coeff 1)^7+((linear a^b).coeff 1)^7) : False := by
  rw [linear_coeff,linear_coeff,linear_coeff,pow_one,mul_pow,mul_pow,
    ← add_mul,← mul_assoc] at hc
  have hx : (↑(2*i.choose 7):K) = ↑((i.choose 1)^7+(b.choose 1)^7) := by
    push_cast
    exact mul_right_cancel₀ (pow_ne_zero 7 ha) hc
  have he := (CharP.natCast_eq_natCast K 7).mp hx
  have h : i = 2 ∧ b = 0 ∨ i = 4 ∧ b = 1 ∨ i = 6 ∧ b = 2 ∨
      i = 8 ∧ b = 3 ∨ i = 10 ∧ b = 4 := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    revert he <;> decide

theorem density {m j b n : ℕ} (hm : 0 < m) (hu : m ≤ 11) (hj : j ≤ 6)
    (he : 3*m = j+7*b) (hv : 2*n = j+7*b) : m+2*j = 14 := by
  have h : m+2*j = 14*(n-m-b) := by omega
  omega

namespace Quartics
variable (q : Quartics f g l A B)
include q

omit [CharP K 7] in
theorem orders (x : K) :
    3*f.rootMultiplicity x = l.rootMultiplicity x+7*A.rootMultiplicity x ∧
    2*g.rootMultiplicity x = l.rootMultiplicity x+7*B.rootMultiplicity x := by
  have ha := congrArg (fun v : K[X] => v.rootMultiplicity x) q.left
  have hb := congrArg (fun v : K[X] => v.rootMultiplicity x) q.right
  rw [order_pow (ne_zero q.f0),rootMultiplicity_mul (mul_ne_zero (ne_zero q.l0)
    (pow_ne_zero _ (ne_zero q.a0))),order_pow (ne_zero q.a0)] at ha
  rw [order_pow (ne_zero q.g0),rootMultiplicity_mul (mul_ne_zero (ne_zero q.l0)
    (pow_ne_zero _ (ne_zero q.b0))),order_pow (ne_zero q.b0)] at hb
  exact ⟨ha,hb⟩

theorem distinct [IsAlgClosed K] : A ≠ B := by
  intro h
  subst A
  obtain ⟨x,hx,hx'⟩ := get_root q.f0 q.live
  have h₁ := q.orders x
  have hi := (order_le_degree f x).trans q.df
  have hj := (order_le_degree l x).trans q.dl
  have ho (y : K) (he : x ≠ y) : f.rootMultiplicity y = 0 ∧ B.rootMultiplicity y = 0 := by
    have h₂ := q.orders y
    have hu := (Cover.two_orders (ne_zero q.f0) he).trans q.df
    have hv := (Cover.two_orders (ne_zero q.l0) he).trans q.dl
    have h₃ := density hx' hi hj h₁.1 h₁.2
    by_cases h₄ : 0 < f.rootMultiplicity y
    · have h₅ := density h₄ (by omega) (by omega) h₂.1 h₂.2
      omega
    omega
  have ht := q.first_seven
  rw [single q.f0 hx (fun _ h => (ho _ h).1),single q.b0 hx (fun _ h => (ho _ h).2)] at ht
  exact no_constant (neg_ne_zero.mpr (inv_ne_zero hx)) hx' hi hj h₁.1
    (h₁.1.trans h₁.2.symm) ht

end Quartics

end J2.Seventeen
