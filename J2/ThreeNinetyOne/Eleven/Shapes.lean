module

public import J2.ThreeNinetyOne.Eleven.Orders
import J2.Cover.Orbit

/-! # The five possible shapes of the two terminal rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 7]
    {f g l t u v : K[X]} {a b c : K} {i j : ℕ}

inductive Shape (f g : K[X]) : Prop
| plus (a : K) (t : K[X]) (ha : a ≠ 0) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (hf : f = linear a^13*t^4) (hg : g = linear a^4*t^5)
| minus (a : K) (t : K[X]) (ha : a ≠ 0) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (hf : f = linear a^3*t^4) (hg : g = linear a^16*t^5)
| both (a b : K) (t : K[X]) (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b)
    (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 1)
    (hf : f = linear a^13*linear b^3*t^4) (hg : g = linear a^4*linear b^16*t^5)
| doublePlus (a : K) (ha : a ≠ 0) (hf : f = linear a^22)
| doubleMinus (a : K) (ha : a ≠ 0) (hf : f = linear a^2)

open scoped Classical

omit [CharP K 7] in
theorem linord (x y : K) (hx : x ≠ 0) (m : ℕ) :
    (linear (-x⁻¹)^m).rootMultiplicity y = if y = x then m else 0 := by
  rw [order_pow (linear_ne _),linear_at hx,rootMultiplicity_mul
    (mul_ne_zero (X_sub_C_ne_zero _) (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hx)))),
    rootMultiplicity_C,rootMultiplicity_X_sub_C]
  split <;> simp

omit [CharP K 7] in
theorem lindeg (x : K) (hx : x ≠ 0) (m : ℕ) : (linear (-x⁻¹)^m).natDegree = m := by
  rw [natDegree_pow,linear_at hx,natDegree_mul (X_sub_C_ne_zero _)
    (C_ne_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hx))),natDegree_C,natDegree_X_sub_C]
  simp

namespace Model
variable (h : Model f g l)
include h

theorem elsewhere {x y : K} (hx : 4*g.rootMultiplicity x < 5*f.rootMultiplicity x)
    (hy : y ≠ x) : 5*f.rootMultiplicity y ≤ 4*g.rootMultiplicity y := by
  by_contra! ht
  have := (Cover.two_orders (ne_zero h.f0) hy).trans h.df
  have := (h.pos x hx).2.1
  have := (h.pos y ht).2.1
  omega

theorem elsewhere' {x y : K} (hx : 5*f.rootMultiplicity x < 4*g.rootMultiplicity x)
    (hy : y ≠ x) : 4*g.rootMultiplicity y ≤ 5*f.rootMultiplicity y := by
  by_contra! ht
  have := (Cover.two_orders (ne_zero h.g0) hy).trans h.dg
  have := (h.neg x hx).2.1
  have := (h.neg y ht).2.1
  omega

variable [IsAlgClosed K]

theorem single {x : K} (hx : 5*f.rootMultiplicity x ≠ 4*g.rootMultiplicity x)
    (he : ∀ y : K, y ≠ x → 5*f.rootMultiplicity y = 4*g.rootMultiplicity y) :
    Shape f g := by
  have ha : x ≠ 0 := (lt_or_gt_of_ne hx).elim (fun v => (h.neg _ v).1) (fun v => (h.pos _ v).1)
  have hn := neg_ne_zero.mpr (inv_ne_zero ha)
  have split (i j : ℕ) (hi : i ≤ f.rootMultiplicity x)
      (hj : 5*f.rootMultiplicity x+4*j = 4*g.rootMultiplicity x+5*i) :
      ∃ t : K[X], t.coeff 0 = 1 ∧ f = linear (-x⁻¹)^i*t^4 ∧ g = linear (-x⁻¹)^j*t^5 ∧
        i+4*t.natDegree ≤ 22 ∧ j+5*t.natDegree ≤ 27 := by
    obtain ⟨t,ht,hf,hg⟩ := pack h.f0 h.g0 (unit_origin_pow (linear_zero (-x⁻¹)) i)
      (unit_origin_pow (linear_zero (-x⁻¹)) j) (by
        intro y
        rw [linord x y ha,linord x y ha]
        split
        · subst y; exact ⟨hi,hj⟩
        rename_i hh
        simp [he y hh])
    have hf' := h.df
    have hg' := h.dg
    rw [hf,natDegree_mul (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (ne_zero ht)),
      lindeg _ ha,natDegree_pow] at hf'
    rw [hg,natDegree_mul (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (ne_zero ht)),
      lindeg _ ha,natDegree_pow] at hg'
    exact ⟨_,ht,hf,hg,hf',hg'⟩
  rcases lt_or_gt_of_ne hx with h₁|h₁
  · obtain ⟨_,_,h₂|h₂⟩ := h.neg _ h₁
    · obtain ⟨t,ht,hf,hg,_,hd⟩ := split 3 16 (by omega) (by omega)
      exact .minus _ t hn ht (by omega) hf hg
    obtain ⟨t,ht,hf,_,_,hd⟩ := split 2 27 (by omega) (by omega)
    rw [eq_C_of_natDegree_eq_zero (by omega : t.natDegree = 0),ht,map_one,one_pow,mul_one] at hf
    exact .doubleMinus _ hn hf
  obtain ⟨_,_,h₂|h₂⟩ := h.pos _ h₁
  · obtain ⟨t,ht,hf,hg,hd,_⟩ := split 13 4 (by omega) (by omega)
    exact .plus _ t hn ht (by omega) hf hg
  obtain ⟨t,ht,hf,_,hd,_⟩ := split 22 3 (by omega) (by omega)
  rw [eq_C_of_natDegree_eq_zero (by omega : t.natDegree = 0),ht,map_one,one_pow,mul_one] at hf
  exact .doublePlus _ hn hf

end Model

namespace Model
variable (h : Model f g l) [IsAlgClosed K]
include h

theorem mixed {x y : K} (hp : 4*g.rootMultiplicity x < 5*f.rootMultiplicity x)
    (hm : 5*f.rootMultiplicity y < 4*g.rootMultiplicity y) : Shape f g := by
  have hn : x ≠ y := by rintro rfl; omega
  obtain ⟨hx,ho,ht⟩ := h.pos _ hp
  obtain ⟨hy,hv,hu⟩ := h.neg _ hm
  have h₁ := (Cover.two_orders (ne_zero h.f0) hn).trans h.df
  have h₂ := (Cover.two_orders (ne_zero h.g0) hn).trans h.dg
  have h₃ := unit_origin_mul (unit_origin_pow (linear_zero (-x⁻¹)) 13)
    (unit_origin_pow (linear_zero (-y⁻¹)) 3)
  have h₄ := unit_origin_mul (unit_origin_pow (linear_zero (-x⁻¹)) 4)
    (unit_origin_pow (linear_zero (-y⁻¹)) 16)
  obtain ⟨t,hb,hf,hg⟩ := pack h.f0 h.g0 h₃ h₄ (by
    intro z
    rw [rootMultiplicity_mul (ne_zero h₃),rootMultiplicity_mul (ne_zero h₄),
      linord x z hx,linord y z hy,linord x z hx,linord y z hy]
    by_cases hzx : z = x
    · subst z; simp only [ite_true,ite_eq_right hn]; constructor <;> omega
    by_cases hzy : z = y
    · subst z; simp only [ite_eq_right hzx,ite_true]; constructor <;> omega
    simp only [ite_eq_right hzx,ite_eq_right hzy,mul_zero,add_zero]
    exact ⟨Nat.zero_le _,(h.elsewhere hp hzx).antisymm (h.elsewhere' hm hzy)⟩)
  have hd := h.df
  rw [hf,natDegree_mul (ne_zero h₃) (pow_ne_zero _ (ne_zero hb)),natDegree_pow,
    natDegree_mul (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (linear_ne _)),
    lindeg x hx,lindeg y hy] at hd
  exact .both _ _ t (neg_ne_zero.mpr (inv_ne_zero hx)) (neg_ne_zero.mpr (inv_ne_zero hy))
    (by simpa using hn) hb (by omega) hf hg

theorem shape : Shape f g := by
  obtain ⟨x,hx⟩ := h.unbalanced
  by_cases he : ∀ y : K, y ≠ x → 5*f.rootMultiplicity y = 4*g.rootMultiplicity y
  · exact h.single hx he
  push Not at he
  obtain ⟨y,hy,hh⟩ := he
  rcases lt_or_gt_of_ne hx with h₁|h₁
  · exact h.mixed (lt_of_le_of_ne (h.elsewhere' h₁ hy) (Ne.symm hh)) h₁
  exact h.mixed h₁ (lt_of_le_of_ne (h.elsewhere h₁ hy) hh)

end Model

end J2.ThreeNinetyOne.Eleven
