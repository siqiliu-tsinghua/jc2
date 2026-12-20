module

public import J2.Five400.Eliminate

/-! # Sparsity of the normalized leading polynomials -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


omit [IsAlgClosed K]

theorem kill (a t g : K) (h : Reduced a (g*t) g (t/3-a*g)) : g = 0 := by
  have h₁ : lin (a*g) t (g^4) = 0 := by
    unfold lin
    linear_combination -3*h.eq16 / 16
  have h₂ : bis (a*g) t (g^4) = 0 := by
    unfold bis
    have ht := h₁
    unfold lin at ht
    linear_combination -3*g*h.eq17 / 17 - 27*a*g*ht / 17
  have h₃ : cubic 1 (a*g) t (g^4) = 0 := by
    unfold cubic
    linear_combination g^2*h.eq18
  have h₄ : lastEq 1 (a*g) t (g^4) = 0 := by
    unfold lastEq
    linear_combination g^3*h.eq19
  exact eq_zero_of_pow_eq_zero (eliminate _ _ _ h₁ h₂ h₃ h₄)

theorem Reduced.sparse {a c g h : K} (r : Reduced a c g h) :
    g = 0 ∧ a = 0 ∧ c = 0 ∧ 6*h^2 = 1 := by
  have hg : g = 0 := by
    apply kill a (3*(a*g+h))
    rw [show g*(3*(a*g+h)) = c by rw [r.third]; ring,show 3*(a*g+h)/3-a*g = h by ring]
    exact r
  subst g
  have hc := r.third
  simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at hc
  subst c
  have he : a^3 = 0 := by linear_combination r.eq19 / 20
  exact ⟨rfl,eq_zero_of_pow_eq_zero he,rfl,by linear_combination r.eq16 / 16⟩

theorem Leading.sparse (l : Leading A B 1 1 J) :
    ∃ h : K, 6*h^2 = 1 ∧
      (∀ j, A.coeff j = small 0 0 0 0 h 0 j) ∧
      ∀ j, B.coeff j = large 0 0 0 0 h 0 j := by
  obtain ⟨a,b,c,g,h,i,ha,hb⟩ := l.models
  obtain ⟨hi,he,hr⟩ := reduce_rows l ha hb
  obtain ⟨rfl,rfl,rfl,hh⟩ := hr.sparse
  norm_num at he
  subst b
  norm_num at hi
  subst i
  exact ⟨h,hh,ha,hb⟩
end J2.Five400
