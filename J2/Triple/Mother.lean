module

public import J2.Triple.Input
public import J2.Univariate.Orders

/-! # The triple mother and the inhomogeneous row of weight 23 -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Triple

variable {K : Type*} [Field K] {α p q J c : K} {P Q : Plane K} {g : Polynomial K} {B : ℤ}

theorem mother_ne (α : K) : mother α ≠ 0 :=
  mul_ne_zero (pow_ne_zero 3 X_ne_zero) (X_add_C_ne_zero _)

theorem mother_degree (α : K) : (mother α).natDegree = 4 := by
  rw [mother,natDegree_mul (pow_ne_zero 3 X_ne_zero) (X_add_C_ne_zero _),
    natDegree_X_pow,natDegree_X_add_C]

theorem scaled_ne (hp : p ≠ 0) (α : K) (n : ℕ) : C p*mother α ^ n ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hp) (pow_ne_zero _ (mother_ne _))

theorem scaled_degree (hp : p ≠ 0) (α : K) (n : ℕ) :
    (C p*mother α ^ n).natDegree = n*4 := by
  rw [natDegree_C_mul hp,natDegree_pow,mother_degree]

theorem scaled_order (hp : p ≠ 0) (ha : α ≠ 0) (n : ℕ) :
    (C p*mother α ^ n).rootMultiplicity (-α) = n := by
  have hs : (mother α).rootMultiplicity (-α) = 1 := by
    rw [mother,rootMultiplicity_mul (mother_ne α),
      rootMultiplicity_eq_zero (by simp [IsRoot,ha]),zero_add,
      simple_order (by simp) (by simp)]
  rw [rootMultiplicity_mul (scaled_ne hp α n),rootMultiplicity_C,zero_add,
    order_pow (mother_ne α),hs,mul_one]

variable [CharZero K]

theorem row_multiple (ha : α ≠ 0) (hp : p ≠ 0) (hg : g ≠ 0)
    (h : RowRel 12 B (C p*mother α^3) g) : (4:ℤ) ∣ B := by
  have ht := h.orders (by decide) (scaled_ne hp α _) hg
    (by rw [scaled_degree hp]; decide) (-α)
  rw [scaled_order hp ha] at ht
  exact ⟨g.rootMultiplicity (-α),by omega⟩

def cubic (α : K) : Polynomial K := X * (X+C α) * (C α - C 4 * X)

theorem cubic_degree (α : K) : (cubic α).natDegree = 3 := by
  have h₁ : (C 4 * (X : Polynomial K)).natDegree = 1 := by
    rw [natDegree_C_mul (by norm_num : (4:K) ≠ 0),natDegree_X]
  have h₂ : (C α - C 4 * X).natDegree = 1 :=
    (natDegree_sub_eq_right_of_natDegree_lt (by rw [h₁,natDegree_C]; decide)).trans h₁
  have h₃ : C α - C 4 * X ≠ 0 := by intro h; simp [h] at h₂
  rw [cubic,natDegree_mul (mul_ne_zero X_ne_zero (X_add_C_ne_zero _)) h₃,h₂,
    natDegree_mul X_ne_zero (X_add_C_ne_zero _),natDegree_X,natDegree_X_add_C]

omit [CharZero K] in
theorem cubic_clock (α : K) :
    4*mother α*derivative (cubic α) - 3*cubic α*derivative (mother α) =
      C (-5*α^2) * mother α := by
  simp only [mother,cubic,derivative_mul,derivative_pow,derivative_X,derivative_C,map_add,
    map_sub,map_ofNat,C_eq_natCast,map_mul,map_neg,map_pow]
  norm_num
  ring

def companion (α : K) : Polynomial K := mother α ^ 5 * cubic α

theorem companion_degree (α : K) : (companion α).natDegree = 23 := by
  have hn : cubic α ≠ 0 := fun he => by have := cubic_degree α; simp [he] at this
  rw [companion,natDegree_mul (pow_ne_zero _ (mother_ne α)) hn,natDegree_pow,mother_degree,cubic_degree]

def operator (f g : Polynomial K) : Polynomial K :=
  12*f*derivative g - 23*g*derivative f

omit [CharZero K] in
theorem companion_eq (α p : K) :
    operator (C p*mother α^3) (companion α) =
    C (-15*p*α^2) * mother α ^ 8 := by
  have h := cubic_clock α
  simp only [operator,companion,derivative_mul,derivative_pow,derivative_C,map_mul,map_pow,
    map_neg,map_ofNat,C_eq_natCast] at h ⊢
  norm_num at h ⊢
  linear_combination 3*C p*mother α^7*h

theorem forced_degree (ha : α ≠ 0) (hp : p ≠ 0) (hc : c ≠ 0)
    (h : operator (C p*mother α^3) g = C c*mother α^8) :
    g.natDegree = 23 := by
  let d := -15*p*α^2
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) (pow_ne_zero _ ha)
  have he : operator (C p*mother α^3) (g-C (c/d)*companion α) = 0 := by
    have hh : operator (C p*mother α^3) (companion α) = C d * mother α^8 :=
      companion_eq _ _
    have hm : C (c/d)*C d = C c := by rw [← map_mul,div_mul_cancel₀ _ hd]
    generalize C p*mother α^3 = f at h hh ⊢
    unfold operator at h hh ⊢
    rw [map_sub,derivative_mul,derivative_C]
    linear_combination h - C (c/d)*hh - mother α^8*hm
  have hr : RowRel 12 23 (C p*mother α^3) (g-C (c/d)*companion α) := by
    norm_num [RowRel,operator] at he ⊢
    exact sub_eq_zero.mp he
  have he' : g-C (c/d)*companion α = 0 := by
    by_contra hn
    exact (show ¬(4:ℤ) ∣ 23 by decide) (row_multiple ha hp hn hr)
  rw [sub_eq_zero.mp he',natDegree_C_mul (div_ne_zero hc hd),companion_degree]

end J2.Triple
