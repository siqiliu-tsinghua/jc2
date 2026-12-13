module

public import J2.Sixfold.Linear.Normal

/-! # Even degree of the discriminant for a constant nonzero ratio -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Linear
open Polynomial

variable {K : Type*} [Field K] {w z : K}

def form (w z : K) (t : Polynomial K) :=
  C (w^2)*(t+X*derivative t)^2 + C (32*w*z^2)*(t^2-t*(X*derivative t)) +
    C (64*z^4)*t^2

variable [CharZero K]

theorem avoid (hz : z ≠ 0) (hc : w^2-4*w*z^2+16*z^4 = 0) (a b : ℤ) (hb : b ≠ 0) :
    (a:K)*w+(b:K)*z^2 ≠ 0 := by
  intro he
  have h₀ : ((↑((2*a+b)^2+12*a^2:ℤ)):K)*z^4 = 0 := by
    push_cast
    linear_combination (a:K)^2*hc + ((b:K)*z^2+4*a*z^2-(a:K)*w)*he
  have hn := Int.cast_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (pow_ne_zero _ hz))
  have : a = 0 := by nlinarith [sq_nonneg (2*a+b),sq_nonneg a]
  subst a
  simp [hb] at hn

theorem avoid_at (hw : w ≠ 0) (hz : z ≠ 0) (hc : w^2-4*w*z^2+16*z^4 = 0) (n : ℕ) :
    w^2*(1+(n:K))^2 + 32*w*z^2*(1-n)+64*z^4 ≠ 0 := by
  intro he
  have ha := avoid hz hc ((1+n)^2-4) (48-32*n) (by omega)
  apply mul_ne_zero hw ha
  push_cast
  linear_combination he - 4*hc

omit [CharZero K] in
theorem radius (t : Polynomial K) : (X*derivative t).natDegree ≤ t.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  cases n with
  | zero => omega
  | succ n => rw [coeff_X_mul,coeff_derivative,coeff_eq_zero_of_natDegree_lt hn,zero_mul]

omit [CharZero K] in
theorem form_cap (w z : K) (t : Polynomial K) :
    (form w z t).natDegree ≤ t.natDegree+t.natDegree := by
  have hb := radius t
  have hh := natDegree_add_le_of_degree_le (le_refl t.natDegree) hb
  have ht := natDegree_pow (p := t) 2
  have hu := natDegree_pow (p := t+X*derivative t) 2
  have hd := natDegree_mul_le (p := t) (q := X*derivative t)
  unfold form
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans (by omega)
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  exact (natDegree_C_mul_le _ _).trans (by omega)

theorem form_degree (hw : w ≠ 0) (hz : z ≠ 0) (hc : w^2-4*w*z^2+16*z^4 = 0)
    (t : Polynomial K) (ht : t ≠ 0) :
    (form w z t).natDegree = t.natDegree+t.natDegree := by
  have hb := radius t
  have he : (X*derivative t).coeff t.natDegree = (t.natDegree:K)*t.leadingCoeff := by
    rw [← coeff_natDegree]
    cases t.natDegree with
    | zero => simp
    | succ n => rw [coeff_X_mul,coeff_derivative]; push_cast; ring
  have hl := le_refl t.natDegree
  have hh := natDegree_add_le_of_degree_le hl hb
  apply natDegree_eq_of_le_of_coeff_ne_zero (form_cap w z t)
  rw [form,sq (t+_),sq t,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_sub,
    coeff_mul_add_eq_of_natDegree_le hh hh,coeff_mul_add_eq_of_natDegree_le hl hb,
    coeff_mul_add_eq_of_natDegree_le hl hl,coeff_add,he,coeff_natDegree]
  intro h₀
  apply mul_ne_zero (avoid_at hw hz hc t.natDegree) (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr ht))
  linear_combination h₀

end J2.Sixfold.Linear
