module

public import J2.Sixfold.Linear.Degree

/-! # Two evaluations of the discriminant of the reduced bracket -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Linear
open Polynomial Double.Cubic

variable {K : Type*} [Field K] {w z : K} {t k : Polynomial K}

def disc (w : K) (k t : Polynomial K) :=
  delta (2*k-3*t^2) (-2*t*(k-t^2)) (C w) (C w*t) (C w*(k-2*t^2))

def q₂ (d k v : Polynomial K) := -3*(4*(d^3-3*d^2*k^2)+6*d^2*k*v)
def q₁ (d t u : Polynomial K) := -3*d^3*(13*t-3*u)
def q₀ (d k t u v : Polynomial K) :=
  3*d^2*(2*d*k-10*d*t^2+6*d*t*u-d*v+8*k^3-12*k^2*t^2-4*k^2*v+6*k*t^2*v)

variable [CharZero K]

theorem formula (w : K) (k t : Polynomial K) :
    let u := X*derivative t
    let v := X*derivative k
    disc w k t = 4*q₂ (C w) k v*q₀ (C w) k t u v-q₁ (C w) t u^2 := by
  have hr : rem0 (-2*t*(k-t^2)) (C w) (C w*t) (C w*(k-2*t^2)) = (C w)^2*k^2 := by
    unfold rem0; ring
  have h₂ : j₂ (-2*t*(k-t^2)) (C w) (C w*t) (C w*(k-2*t^2)) =
      q₂ (C w) k (X*derivative k) := by
    rw [j₂,hr]
    norm_num [q₂,eulerOp,derivative_mul,derivative_pow,map_ofNat]
    ring
  have h₁ : j₁ (C w) (C w*t) = q₁ (C w) t (X*derivative t) := by
    norm_num [j₁,q₁,eulerOp,derivative_mul,derivative_pow,map_ofNat]
    ring
  have h₀ : j₀ (2*k-3*t^2) (-2*t*(k-t^2)) (C w) (C w*t) (C w*(k-2*t^2)) =
      q₀ (C w) k t (X*derivative t) (X*derivative k) := by
    rw [j₀,hr]
    norm_num [q₀,derivative_mul,derivative_pow,map_ofNat]
    ring
  dsimp only
  rw [disc,delta,h₂,h₁,h₀]

theorem quadratic (w : K) (t : Polynomial K) (he : X*derivative k = 2*k) :
    disc w k t = C (-81*w^6)*(t+X*derivative t)^2 := by
  have h := formula w k t
  dsimp only at h
  rw [h,he]
  simp only [q₂,q₁,q₀,map_mul,map_neg,map_ofNat,map_pow]
  ring

theorem constant_disc (w z : K) (t : Polynomial K) :
    disc w (C z) t = C (-288*w^4*z*(w-3*z^2)*(w+4*z^2)) - C (81*w^4)*form w z t := by
  have h := formula w (C z) t
  dsimp only at h
  rw [h,derivative_C,mul_zero]
  simp only [q₂,q₁,q₀,form,map_mul,map_add,map_sub,map_neg,map_ofNat,map_pow]
  ring

theorem no_quadratic (hw : w ≠ 0) (he : X*derivative k = 2*k)
    (hd : (disc w k t).natDegree = 5) : False := by
  rw [quadratic w t he,natDegree_C_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hw)),
    natDegree_pow] at hd
  omega

theorem no_constant (hw : w ≠ 0) (hz : z ≠ 0) (hc : w^2-4*w*z^2+16*z^4 = 0)
    (hd : (disc w (C z) t).natDegree = 5) : False := by
  rw [constant_disc] at hd
  have hh := hd.ge.trans (natDegree_sub_le _ _)
  rw [natDegree_C,natDegree_C_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hw))] at hh
  have hu := form_cap w z t
  have hn : 0 < t.natDegree := by omega
  have ht : t ≠ 0 := by intro ht; simp [ht] at hn
  rw [natDegree_sub_eq_right_of_natDegree_lt (by
    rw [natDegree_C,natDegree_C_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hw))]
    omega),natDegree_C_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hw)),
    form_degree hw hz hc t ht] at hd
  omega

end J2.Sixfold.Linear
