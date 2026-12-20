module

public import J2.ThreeEightyNine.Jet.Affine

/-! # Parametrization of the three ratios in characteristic 1789 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother

variable {K : Type*} [Field K] {a b c x y z u v w q t d e r s m : K} {L W : K[X]}

theorem circle [CharP K 1789] (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hm : m ≠ 0) (he : z^2 = m^2*(x^2+y^2)) :
    ∃ t d, disc t ≠ 0 ∧ d*x = arm t ∧ d*y = leg t ∧ d*z = -(m*den t) := by
  let P := -(m*y)/z
  let R := -(m*x)/z
  have hp : P ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hm hy)) hz
  have hr : R ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hm hx)) hz
  have hh : P^2+R^2 = 1 := by
    dsimp only [P,R]
    field_simp
    linear_combination -he
  have hi : 1+P ≠ 0 := by
    intro hi
    have hj : P = -1 := by linear_combination hi
    rw [hj] at hh
    exact pow_ne_zero 2 hr (by linear_combination hh)
  let t := R/(1+P)
  have ht : t*(1+P) = R := div_mul_cancel₀ _ hi
  have hv : den t*(1+P) = 2 := by
    apply mul_right_cancel₀ hi
    unfold den
    linear_combination (t*(1+P)+R)*ht + hh
  have hn : den t ≠ 0 := by
    intro h
    rw [h,zero_mul] at hv
    exact (show (2:K) ≠ 0 by simpa using (small_ne (K:=K) (n:=2)
      (by decide) (by decide))) hv.symm
  have ha : arm t = R*den t := by
    unfold arm
    linear_combination -t*hv+den t*ht
  have hl : leg t = P*den t := by
    unfold leg den at *
    linear_combination -hv
  refine ⟨t,-(m*den t)/z,?_,?_,?_,div_mul_cancel₀ _ hz⟩
  · rw [disc,hl,ha]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp hn) (mul_ne_zero hr hn)) hn
  · rw [ha]; dsimp only [R]; ring
  · rw [hl]; dsimp only [P]; ring

theorem sides (hab : a ≠ b) (hca : c ≠ a)
    (h : sqVal b c a y = sqVal a b c x)
    (k : sqVal c a b z + m^2*sqVal a b c x = 0) :
    (b-c)*y^2 = (c-a)*x^2 ∧ (b-c)*z^2 = m^2*(b-a)*x^2 := by
  unfold sqVal at h k
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hab.symm)
    linear_combination h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hca)
  linear_combination -k

theorem coordinates [CharP K 1789] (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hm : m ≠ 0)
    (h : sqVal b c a y = sqVal a b c x)
    (k : sqVal c a b z + m^2*sqVal a b c x = 0) :
    ∃ t d r s, disc t ≠ 0 ∧ r ≠ 0 ∧
      d*x = arm t ∧ d*y = leg t ∧ d*z = -(m*den t) ∧
      r*a+s = 0 ∧ r*b+s = middle t ∧ r*c+s = last t := by
  obtain ⟨hs,ht⟩ := sides hab hca h k
  obtain ⟨t,d,hd,hx,hy,hz⟩ := circle hx hy hz hm (by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
    linear_combination ht - m^2*hs)
  let r := middle t/(b-a)
  have hb := sub_ne_zero.mpr hab.symm
  have hr : r*(b-a) = middle t := div_mul_cancel₀ _ hb
  have hn : r ≠ 0 := div_ne_zero (pow_ne_zero 2 (legs hd).2.2) hb
  refine ⟨t,d,r,-(r*a),hd,hn,hx,hy,hz,by ring,by linear_combination hr,?_⟩
  have he : middle t = arm t^2+leg t^2 := by unfold middle arm den leg; ring
  have hi : last t = (d*y)^2 := by rw [hy]; rfl
  rw [← hx,← hy] at he
  rw [hi]
  apply mul_left_cancel₀ hb
  linear_combination (c-a)*hr + (c-a)*he - d^2*hs

theorem angles [CharP K 1789] (A B : K) (h : alt A B = 0) :
    B+193^2*A = 0 ∨ B+241^2*A = 0 ∨ B+724^2*A = 0 := by
  have hp : (1789:K) = 0 := by simpa using CharP.cast_eq_zero K 1789
  have h7 : (7:K) ≠ 0 := by simpa using (small_ne (K:=K) (n:=7) (by decide) (by decide))
  have he : 7*((B+193^2*A)*((B+241^2*A)*(B+724^2*A))) = 0 := by
    unfold alt at h
    linear_combination h + (2424*A*B^2+203986641*A^2*B+4437246290435*A^3)*hp
  simpa only [mul_eq_zero,h7,false_or] using he

end J2.ThreeEightyNine.Jet
