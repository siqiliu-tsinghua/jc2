module

public import J2.TripleClock.Survival

/-! # Conic parametrization of the two terminal label ratios -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}
variable [CharP K 61] {r s t v A : K}

theorem label_values (h : label k) : k = 9 ∨ k = 11 := by
  have hz : (61:K) = 0 := by simpa using CharP.cast_eq_zero K 61
  have he : (k-9)*(k-11) = 0 := by
    unfold label at h
    linear_combination h - 4*hz
  simpa [sub_eq_zero] using he

theorem label_ne (h : label k) : k ≠ 0 := by
  have hz : (61:K) = 0 := by simpa using CharP.cast_eq_zero K 61
  rcases label_values h with rfl | rfl <;> grind

def branch (e : K) : Prop := e = 38 ∨ e = 53 ∨ e = 60

theorem labels (h : label k) (h' : label l) : branch (-k/l) := by
  have hl := label_ne h'
  have hz : (61:K) = 0 := by simpa using CharP.cast_eq_zero K 61
  rw [branch,div_eq_iff hl,div_eq_iff hl,div_eq_iff hl]
  rcases label_values h with rfl | rfl <;> rcases label_values h' with rfl | rfl <;> grind

structure Regular (z w : K) (L : K[X]) : Prop where
  zn : z ≠ 0
  wn : w ≠ 0
  zw : z-w ≠ 0
  wz : L.eval w ≠ 0
  atZero : L.eval 0 ≠ 0

omit [CharP K 61] in
theorem regular (hd : d ≠ 0) (he : clockOp (cubic z w) L R = C d) : Regular z w L := by
  have hw := congrArg (eval w) he
  have hz := congrArg (eval 0) he
  simp [clockOp,cubic,derivative_mul] at hw hz
  constructor <;> intro h <;> apply hd
  · simpa [h] using hz.symm
  · simpa [h] using hz.symm
  · simpa [sub_eq_zero.mp h] using hw.symm
  · simpa [h] using hw.symm
  · simpa [h] using hz.symm

structure Ratios (z w e r s : K) (L : K[X]) : Prop where
  square : r^2*z = -w
  pair : L.eval z = r^3*L.eval w
  third : L.eval 0 = s*(1+r^2)*L.eval w
  conic : s^2 = e*(1+r^2)
  unit : 1+r^2 ≠ 0
  rn : r ≠ 0
  sn : s ≠ 0

theorem Match.ratios (h : Match z w k l L) (hn : Regular z w L) :
    ∃ r s : K, Ratios z w (-k/l) r s L := by
  obtain ⟨hz,hw,hd,hv,hu⟩ := hn
  have hk := label_ne h.first
  have hl := label_ne h.other
  have he : z^3*(L.eval z)^2 = -w^3*(L.eval w)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero hk (pow_ne_zero 3 hd))
    linear_combination h.pair
  let r := -(z*L.eval z)/(w*L.eval w)
  have hr : r^2*z = -w := by
    unfold r
    field_simp
    linear_combination he
  have hr' : L.eval z = r^3*L.eval w := by
    apply mul_left_cancel₀ hz
    have h₁ : r*(w*L.eval w) = -(z*L.eval z) := div_mul_cancel₀ _ (mul_ne_zero hw hv)
    linear_combination h₁ - r*L.eval w*hr
  have hd' : (1+r^2)*z = z-w := by linear_combination hr
  have ha := left_ne_zero_of_mul (hd'.trans_ne hd)
  let s := L.eval 0/((1+r^2)*L.eval w)
  have hs : L.eval 0 = s*(1+r^2)*L.eval w := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (mul_ne_zero ha hv)).symm
  have hn : r ≠ 0 := fun h₀ => hw (by simpa [h₀] using hr.symm)
  refine ⟨r,s,hr,hr',hs,?_,ha,hn,div_ne_zero hu (mul_ne_zero ha hv)⟩
  have hx := h.third
  rw [show w-z = -((1+r^2)*z) by rw [hd']; ring,hs] at hx
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero hz hw))
    (pow_ne_zero 2 (mul_ne_zero ha hv)))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff hl]
  linear_combination -hx

/-- The nondegenerate locus of the conic is covered by a single affine parameter. -/
theorem parametrize (hs : s^2 = e*(1+r^2)) (hu : 1+r^2 ≠ 0)
    (hr : r ≠ 0) (hn : s ≠ 0) :
    ∃ t, r*(t^2+e) = 11*(t^2-e) ∧ s*(t^2+e) = 2*e*t ∧
      t^2+e ≠ 0 ∧ t*(t^4-e^2) ≠ 0 := by
  have hz : (61:K) = 0 := by simpa using CharP.cast_eq_zero K 61
  have hi : (11:K)^2 = -1 := by linear_combination 2*hz
  have hi' : (11:K) ≠ 0 := by grind
  have hb : (11:K)-r ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,hi] at hu
    simp at hu
  have he : e ≠ 0 := left_ne_zero_of_mul (hs.symm.trans_ne (pow_ne_zero 2 hn))
  let t := 11*s/(11-r)
  have ht : t*(11-r) = 11*s := div_mul_cancel₀ _ hb
  have ht' : t ≠ 0 := div_ne_zero (mul_ne_zero hi' hn) hb
  have hc : t^2*(11-r) = (11+r)*e := by
    apply mul_right_cancel₀ hb
    linear_combination (t*(11-r)+11*s)*ht + 11^2*hs + r^2*e*hi
  have ha : r*(t^2+e) = 11*(t^2-e) := by linear_combination -hc
  have hd : s*(t^2+e) = 2*e*t := by
    apply mul_right_cancel₀ hb
    linear_combination s*hc - 2*e*ht
  have hv : t^2+e ≠ 0 := right_ne_zero_of_mul (hd.trans_ne
    (mul_ne_zero (mul_ne_zero (by grind) he) ht'))
  have hw : t^2-e ≠ 0 := right_ne_zero_of_mul (ha.symm.trans_ne (mul_ne_zero hr hv))
  refine ⟨t,ha,hd,hv,mul_ne_zero ht' ?_⟩
  rw [show t^4-e^2 = (t^2+e)*(t^2-e) by ring]
  exact mul_ne_zero hv hw

end J2.TripleClock
