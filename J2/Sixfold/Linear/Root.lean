module

public import J2.Sixfold.Linear.Rows

/-! # The quadratic constraint on the constant ratio at a common root -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Linear

variable {K : Type*} [Field K] [CharZero K] {n a k d t z : K}

theorem constraint (hd : d ≠ 0) (hk : k ≠ 0) {r : K} (hr : r = n^2+a*n+k)
    (h : Root (n*(r+k)) (d*r) (d^2*(n+a)) (n^2+2*r) (d*(2*n+a)) (d^2)) :
    d^2-4*d*k^2+16*k^4 = 0 := by
  have hu := h.u
  have hv : 2*n*(r+k)*r+3*d*(n+a) = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination h.v - 2*n*(r+k)*hu
  have hx : 2*k*n^2-2*r^2-2*k^2+d = 0 := by
    apply mul_left_cancel₀ (show 3*d ≠ 0 by exact mul_ne_zero (by norm_num) hd)
    linear_combination h.dv - 6*(n^2+2*r)*hu + 6*d*(r+k)*hr
  have hs : r^2+3*k^2 = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination -n*(r+k)*hv + 2*r*hu - 3*d*(r+k)*hr
  have hn : r+k ≠ 0 := by
    intro he
    apply (show (4:K)*k^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hk))
    linear_combination hs - (r-k)*he
  have he : d = 2*k*(r+k) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) hk) hn)
    linear_combination 2*k*hu - (r+k)^2*hx + (d-2*(r+k)^2)*hs
  rw [he]
  linear_combination 4*k^2*hs

theorem condition (hd : d ≠ 0) (hk : k ≠ 0)
    (h : At (2*k-3*t^2) (-2*t*(k-t^2)) d (d*t) (d*(k-2*t^2)) z) :
    d^2-4*d*k^2+16*k^4 = 0 := by
  apply constraint (n := z-t) (a := 3*t) hd hk rfl
  unfold At at h
  convert h using 1 <;> ring

theorem zero_case {b c w : K} (hw : w ≠ 0) (h : At b c 0 0 w 0) : False := by
  have h₁ := h.u
  have h₂ := h.v
  have hh : c*w = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    linear_combination h₂ - 2*c*h₁
  rw [(mul_eq_zero.mp hh).resolve_right hw] at h₁
  apply (show 2*w ≠ 0 by exact mul_ne_zero (by norm_num) hw)
  linear_combination h₁

end J2.Sixfold.Linear
