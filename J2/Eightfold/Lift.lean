module

public import J2.Eightfold.Light

/-! # Recovering the four divisibilities from the actual unscaled sextic -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Light
open MvPolynomial NinetyNine.Eight Double.Cubic

variable {K : Type*} [Field K] {P U S T L : Plane K} {F : Family K}
  {c : K} {A B D G t : Polynomial K}

theorem raw (h : Scaled U P 2 F) (c : K) (n j : ℕ) (hn : n+2*j = 10) :
    F.poly^n ∣ slice (P+C c*along (s F)^2) j := by
  rw [slice_add,slice_scale,← map_pow,slice_along]
  apply dvd_add
  · have hc : r F^j*slice P j = s F^2*slice U j := by
      rw [← slice_scaleY,h.eqn,← map_pow,slice_along_mul]
    apply (mul_dvd_mul_iff_right (pow_ne_zero (2*j) F.ne)).mp
    rw [← pow_add,hn]
    rw [r,s,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at hc
    apply (coprime F).symm.pow.dvd_of_dvd_mul_left (y := Polynomial.X^(3*j))
    rw [mul_comm _ (F.poly^_),← mul_assoc,hc]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · apply dvd_mul_of_dvd_right
    split
    · rw [s,mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _

def plus (G : Polynomial K) := subst (x K) (y K+along G)

local notation "a" => slice S 1
local notation "b" => slice S 0
local notation "d" => slice T 2
local notation "e" => slice T 1
local notation "f" => slice T 0

theorem s_poly (h : Base S T L) (G : Polynomial K) :
    plus G S = y K^3 + along (3*G)*y K^2 + along (3*G^2+a)*y K^1 + along (G^3+a*G+b) := by
  have hs : S = y K^3+along a*y K^1+along b := by
    apply slice_ext
    intro j
    rw [slice_add,slice_add,slice_y_pow,slice_along_term,slice_along]
    by_cases hj : j ≤ 3
    · interval_cases j <;> simp [h.s_top,h.s2]
    · rw [h.s_high (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),zero_add,zero_add]
  conv_lhs => rw [hs]
  simp only [plus,map_add,map_pow,map_mul,subst_y,subst_along,map_ofNat]
  ring

theorem t_poly (h : Base S T L) (G : Polynomial K) :
    plus G T = along d*y K^2 + along (2*G*d+e)*y K^1 + along (G^2*d+G*e+f) := by
  have ht : T = along d*y K^2+along e*y K^1+along f := by
    apply slice_ext
    intro j
    rw [slice_add,slice_add,slice_along_term,slice_along_term,slice_along]
    by_cases hj : j ≤ 2
    · interval_cases j <;> simp
    · rw [h.t_high (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),zero_add,zero_add]
  conv_lhs => rw [ht]
  simp only [plus,map_add,map_pow,map_mul,subst_y,subst_along,map_ofNat]
  ring

theorem recovered (h : Base S T L) (hp : Scaled U P 2 F)
    (hx : plus G (S^2+C (2:K)*T) = P+C c*along (s F)^2)
    (he : e = d*t) (hf : 2*f = d*(a-t^2)) : Cuts F.poly G a b d t := by
  have hd (n j : ℕ) (hn : n+2*j = 10) :
      F.poly^n ∣ slice (plus G S*plus G S) j + Polynomial.C 2*slice (plus G T) j := by
    rw [← slice_scale,← slice_add]
    have ht := raw hp c n j hn
    rw [← hx,map_add,map_pow,map_mul,show plus G (C (2:K)) = C 2 from subst_C _ _ _,sq] at ht
    exact ht
  have h₄ := hd 2 4 (by decide)
  have h₃ := hd 4 3 (by decide)
  have h₂ := hd 6 2 (by decide)
  have h₀ := hd 10 0 (by decide)
  simp only [slice_mul,s_poly h,t_poly h,Finset.sum_range_succ,Finset.sum_range_zero,
    slice_add,slice_along,slice_y_pow] at h₄ h₃ h₂ h₀
  norm_num [map_ofNat] at h₄ h₃ h₂ h₀
  refine ⟨?_,?_,?_,?_⟩
  · convert h₄ using 1
    ring
  · convert h₃ using 1
    ring
  · convert h₂ using 1
    ring
  · rw [he] at h₀
    convert h₀ using 1
    linear_combination -hf

end J2.Eightfold.Light
