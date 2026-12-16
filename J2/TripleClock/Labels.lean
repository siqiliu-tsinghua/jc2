module

public import J2.TripleClock.Clock

/-! # Eliminating the three amplitudes and choosing the equal pair of terminal labels -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}

def factor (k z w u : K) (L : K[X]) := k*((z-w)*(z-u))^3*(L.eval z)^2

theorem repeated (hk : label k) (hl : label l) (hj : label j) :
    k = l ∨ l = j ∨ j = k := by
  unfold label at *
  by_cases h : k = l
  · exact .inl h
  by_cases g : l = j
  · exact .inr (.inl g)
  have hk' : k+l-20 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination hk-hl
  have hl' : l+j-20 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr g)
    linear_combination hl-hj
  exact .inr (.inr (by linear_combination hl'-hk'))

theorem match_of_labels (hk : label k) (hl : label l)
    (hp : factor k z w u L = factor k w u z L)
    (ht : factor k w u z L = factor l u z w L) :
    Match (z-u) (w-u) k l (L.comp (X+C u)) := by
  unfold factor at *
  refine ⟨hk,hl,?_,?_⟩ <;>
    simp only [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,zero_add]
  · linear_combination hp
  linear_combination ht

variable [CharZero K]

omit [CharZero K] in
private theorem regroup (x y v c : K) :
    13^3*(x*y)^13*(c*x^3*v^2) = 13^3*c*(x^8*v)^2*y^13 := by ring

theorem linked {p q r D : K}
    (hz : z ≠ w) (hu : z ≠ u) (hp : p ≠ 0)
    (hc : p+q+r = 0) (hc' : z*p+w*q+u*r = 0)
    (hk : 256*D^3 = 13^3*k*(((z-w)*(z-u))^8*L.eval z)^2*p^13)
    (hl : 256*D^3 = 13^3*l*(((w-u)*(w-z))^8*L.eval w)^2*q^13) :
    factor k z w u L = factor l w u z L := by
  have he : (z-w)*(z-u)*p = (w-u)*(w-z)*q := by
    linear_combination (z-w)*(hc'-u*hc)
  have hn := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hu)) hp
  have ht : 13^3*((z-w)*(z-u)*p)^13*factor k z w u L = 256*D^3 := by
    rw [hk,factor,regroup]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 (by norm_num : (13:K) ≠ 0))
    (pow_ne_zero 13 hn))
  rw [ht,he,hl,factor,regroup]

theorem assemble (he : clockOp ((X-C z)*(X-C w)*(X-C u)) L R = 1)
    (hl : L.Monic) (dl : L.natDegree = 3) (dr : R.natDegree = 12)
    (hzw : z ≠ w) (hwu : w ≠ u) (huz : u ≠ z)
    (h₁ : label k) (h₂ : label l) (h₃ : label j)
    (hp : factor k z w u L = factor l w u z L) (ht : factor l w u z L = factor j u z w L) :
    ∃ (z w k l : K) (L R V : K[X]), z ≠ 0 ∧ Model z w k l L R V := by
  rcases repeated h₁ h₂ h₃ with rfl|rfl|rfl
  · obtain ⟨L',R',V,t⟩ := model he hl dl dr (match_of_labels h₁ h₃ hp ht)
    exact ⟨_,_,_,_,_,_,_,sub_ne_zero.mpr huz.symm,t⟩
  · rw [show (X-C z)*(X-C w)*(X-C u) = (X-C w)*(X-C u)*(X-C z) by ring] at he
    obtain ⟨L',R',V,t⟩ := model he hl dl dr (match_of_labels h₂ h₁ ht (hp.trans ht).symm)
    exact ⟨_,_,_,_,_,_,_,sub_ne_zero.mpr hzw.symm,t⟩
  rw [show (X-C z)*(X-C w)*(X-C u) = (X-C u)*(X-C z)*(X-C w) by ring] at he
  obtain ⟨L',R',V,t⟩ := model he hl dl dr (match_of_labels h₃ h₂ (hp.trans ht).symm hp)
  exact ⟨_,_,_,_,_,_,_,sub_ne_zero.mpr hwu.symm,t⟩

end J2.TripleClock
