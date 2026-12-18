module

public import J2.Orbit360.AxisDifference

/-! # Comparison of the two axis tangents -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

namespace Quint
variable {K : Type*} [Field K] {p q r u w v f g l h P Q R S T : K[X]}
    {a b c d e t z : K} {n m i j k s : ℕ}

variable [CharZero K]

theorem scalar (hn : a ≠ 0) (he : b^3 = a^5)
    (hf : d*(b*10)-a*6*t = 0)
    (hs : d*((10*a^3*d^2-3*b*t^2)*20)-a*6*(10*a^2*d^3-t^3) = 0) :
    d = 0 := by
  apply eq_zero_of_pow_eq_zero (n := 3)
  apply mul_left_cancel₀ (pow_ne_zero 5 hn)
  linear_combination (9/10)*(a^2*hs - (-(a*t)^2+25*(a*t)*(b*d)/3+125*(b*d)^2/9)*hf
    + (1250/9)*d^3*he)

theorem tangents (hu : Head u 6 a) (hw : Head w 10 b) (hv : Head v 4 t)
    (hG : Head P 20 (10*a^3*d^2-3*b*t^2)) (hH : Head Q 15 (10*a^2*d^3-t^3))
    (hB : Head R 20 (3*b^2)) (hn : a ≠ 0) (hb : b ≠ 0) (he : b^3 = a^5)
    (hid : X*C d*derivative P-derivative u*Q = X*R*(C d*derivative w-derivative u*v)) :
    d = 0 ∧ v = 0 := by
  have h₁ := ((Head.variable_head.mul (Head.const d)).mul hG.deriv).sub (hu.deriv.mul hH)
  have h₂ := Head.variable_head.mul hB
  have h₃ := ((Head.const d).mul hw.deriv).sub (hu.deriv.mul hv)
  have ht : 1*(3*b^2) ≠ 0 := by norm_num [hb]
  have hz := eq_zero_of_dvd_of_natDegree_lt (dvd_of_mul_right_eq _ hid.symm)
    (h₁.bound.trans_lt (by rw [h₂.exact_degree ht]; decide))
  have hs := h₁.vanishes hz
  rw [hid] at hz
  have hf := (mul_eq_zero.mp hz).resolve_left (fun h => ht (h₂.vanishes h))
  have hf' := h₃.vanishes hf
  norm_num at hf' hs
  have hd := scalar hn he hf' hs
  refine ⟨hd,?_⟩
  rw [hd,map_zero,zero_mul,zero_sub,neg_eq_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_left
    (fun h => (show a*((5:ℕ)+1:K) ≠ 0 by norm_num [hn]) (hu.deriv.vanishes h))

theorem mismatch (hx : Near p q r)
    (hp : p = u+X*C d) (hq : q = w+X*v)
    (hP : p.comp (-X) = u-X*C d) (hQ : q.comp (-X) = w-X*v)
    (hu : Head u 6 a) (hw : Head w 10 b) (hv : Head v 4 t)
    (hr : r.natDegree ≤ 14) (hn : a ≠ 0) (hb : b ≠ 0) (he : b^3 = a^5) :
    d = 0 ∧ v = 0 := by
  subst p q
  obtain ⟨f,g,l,L,N,_,_,hl,hL,hN,h₁,h₂,h₃⟩ :=
    hx.correction (View.first hu.bound d _) (View.second hw.bound hv.bound d u) hP hQ
  have hG := even hu hw hv (hL.degree (by decide : 28 ≤ 18+10)) hr h₁ h₂
  have hH := odd hu hv (hN.degree (by decide : 28 ≤ 13+15)) hr h₁ h₂
  have hB : Head (3*w^2-l) 20 (3*b^2) := by
    simpa [map_ofNat] using ((hw.pow 2).scale 3).sub
      (Head.lower ((hl.degree (by decide : 28 ≤ 18+10)).trans_lt (by decide : 18 < 20)))
  refine tangents hu hw hv hG hH hB hn hb he ?_
  rw [map_sub,map_sub,derivative_pow,derivative_pow]
  norm_num [map_ofNat]
  linear_combination -h₃

end Quint

end J2.Orbit360
