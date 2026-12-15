module

public import J2.DoubleSeven.Unique

/-! # Exact symmetry of the angular data and the translated cubic -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular Good IsLocalRing

variable {K : Type*} [Field K] {B : ValuationSubring K} {i j : Fin 5}
    {p ν p' ν' h r s u v k x y w₀ w₁ A t e l q n : K}
    {r' s' u' v' h' k' : ResidueField B}

variable [CharZero K] [CharP (ResidueField B) 5189]

omit [CharZero K] in
theorem minus_one (hz : Red B h (-1)) (he : h^3 = -1) : h = -1 := by
  have hv := ((hz.pow 2).sub hz).add (Red.one _)
  have hm : (-1:ResidueField B)^2-(-1)+1 ≠ 0 := by
    rw [show (-1:ResidueField B)^2-(-1)+1 = 3 by ring,← Nat.cast_ofNat,Ne,
      CharP.cast_eq_zero_iff _ 5189]
    decide
  have hf : (h+1)*(h^2-h+1) = 0 := by linear_combination he
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hf).resolve_right (hv.ne hm))

theorem Linked.symmetric (d : Linked h r u x y e l t k A n) (w : Coupled h r s u v x y l q t w₀ w₁)
    (g : Chosen B i p ν r s) (f : Chosen B j p' ν' u v)
    (ht : (ν/p^5)*h^3 = -(ν'/p'^5)) :
    h = -1 ∧ r = u ∧ s = v ∧ k = -1 ∧ 2*n = 1 ∧ x = y := by
  obtain ⟨rfl,hz⟩ := d.align g f ht w
  obtain ⟨rfl,rfl,rfl,rfl⟩ := g.unique f
  have hh : h = -1 := by
    apply minus_one hz
    apply mul_left_cancel₀ (g.invariant.ne (matched i).2.2.1)
    rw [ht,mul_neg_one]
  have hk : k = -1 := by
    have he := mul_right_cancel₀ g.nonzero d.ratio
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hi|hi
    · exact hi.trans hh
    have hp := d.inverse
    rw [hi,hh,neg_neg,sub_self,zero_mul] at hp
    exact (zero_ne_one hp).elim
  refine ⟨hh,rfl,rfl,hk,?_,?_⟩
  · have hi := d.inverse
    rw [hk] at hi
    linear_combination hi
  · have hd := d.left
    have hu := d.right
    rw [hk] at hu
    rw [hh] at hu hd
    unfold adjust gap₂ at hu hd
    linear_combination hd+hu

theorem Linked.center {a c : K}
    (d : Linked h r u x y e l t k A (a+c)) (w : Coupled h r s u v x y l q t w₀ w₁)
    (g : Chosen B i p ν r s) (f : Chosen B j p' ν' u v)
    (ht : (ν/p^5)*h^3 = -(ν'/p'^5)) (he : e ≠ 0)
    (hx : x = e*(c-1)-l) (hy : y = h*(e*(c-1)+e)-l) :
    h = -1 ∧ r = u ∧ s = v ∧ c = 1/2 ∧ a = 0 := by
  obtain ⟨hh,hr,hs,_,hn,hxy⟩ := d.symmetric w g f ht
  rw [hh] at hy
  have hc : c = 1/2 := by
    apply mul_left_cancel₀ he
    linear_combination (hxy-hx+hy)/2
  rw [hc] at hn
  exact ⟨hh,hr,hs,hc,by linear_combination hn/2⟩

end Extra

end J2.DoubleSeven
