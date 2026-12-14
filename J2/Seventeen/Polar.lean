module

public import J2.Seventeen.Split

/-! # A common polar derivative bounds all odd and repeated roots of the second quartic -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {f g l A B : Polynomial K}
variable [IsAlgClosed K] {T R : K[X]} {a b : K}

def polar (p : K[X]) := 4*p-X*derivative p

omit [IsAlgClosed K] [CharP K 7] in
theorem polar_degree (p : K[X]) : (polar p).natDegree ≤ p.natDegree := by
  have h := natDegree_mul_le (p := (4:K[X])) (q := p)
  rw [natDegree_ofNat,zero_add] at h
  exact (natDegree_sub_le ..).trans (max_le h (radial_le p))

omit [IsAlgClosed K] in
theorem four_ne : (4:K) ≠ 0 := natCast_nonzero (by decide : 0 < 4) (by decide : 4 < 7)

omit [IsAlgClosed K] in
theorem polar_ne (hp : A.coeff 0 = 1) : polar A ≠ 0 := by
  intro hz
  have he := congrArg (eval 0) hz
  simp only [polar,eval_sub,eval_mul,eval_X,eval_ofNat,eval_zero,zero_mul,sub_zero,
    ← coeff_zero_eq_eval_zero,hp,mul_one] at he
  exact four_ne he

theorem polar_dvd (q : Quartics f g l A B) (hr : R.coeff 0 = 1)
    (hv : ∀ x, 2 ∣ B.rootMultiplicity x+R.rootMultiplicity x) :
    B ∣ R*polar A^2 := by
  classical
  have he : polar A = polar B := by
    obtain ⟨d,hd⟩ := q.shift
    rw [hd,polar,polar,derivative_add,derivative_C_mul,derivative_pow,C_eq_natCast,derivative_X]
    norm_num
    ring
  rw [he]
  have hn := mul_ne_zero (ne_zero hr) (pow_ne_zero 2 (polar_ne q.b0))
  rw [(IsAlgClosed.splits B).dvd_iff_roots_le_roots (ne_zero q.b0) hn,
    Multiset.le_iff_count]
  intro x
  have hd : (X-C x)^(B.rootMultiplicity x-1) ∣ polar B := by
    have hb := pow_rootMultiplicity_dvd B x
    exact dvd_sub (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hb) _)
      (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hb) _)
  have hi := (le_rootMultiplicity_iff (polar_ne q.b0)).mpr hd
  rw [count_roots,count_roots,rootMultiplicity_mul hn,order_pow (polar_ne q.b0)]
  have ht := hv x
  omega

theorem full_one (q : Quartics f g l A B) : A.natDegree = 4 ∨ B.natDegree = 4 := by
  obtain ⟨d,hd,he⟩ := q.shift_ne
  have ha : (C d*X^4).natDegree ≤ max A.natDegree B.natDegree := by
    rw [show C d*X^4 = A-B by linear_combination -he]
    exact natDegree_sub_le ..
  rw [natDegree_C_mul hd,natDegree_X_pow] at ha
  have := q.bounds
  omega

omit [IsAlgClosed K] [CharP K 7] in
theorem budget (q : Quartics f g l A B) (t : Split A T a) (hr : R.coeff 0 = 1)
    (hl : l = T^2*R^3) : 2*T.natDegree+3*R.natDegree ≤ 6 := by
  have h := q.dl
  rw [hl,natDegree_mul (pow_ne_zero _ (ne_zero t.base)) (pow_ne_zero _ (ne_zero hr)),
    natDegree_pow,natDegree_pow] at h
  exact h

end J2.Seventeen
