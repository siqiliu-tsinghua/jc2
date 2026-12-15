module

public import J2.FivePair.Determinant
public import J2.GD.Jet.Resonance

/-! # Compressing the determinant and reading the top of the third row -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD

variable {K : Type*} [Field K] {A B D N U V T R f g s l W : K[X]}
    {a b c d e J u v t k w : K} {m n p q r i : ℕ}


structure Tail (f U s V W : K[X]) (u J k : K) : Prop where
  series : Jet 3 2 11 f s
  cut : ∀ i : ℕ, 0 < i → V.coeff i = -k*s.coeff (i+7)
  reflected : reflect 21 U = C (4*u^4/(3*J))*expand K 4 W
  difference : Agree 4 W (theta 3 2 f V-(↑(2:ℕ):K[X])*↑(7:ℕ)*f*V)

variable [CharZero K]

theorem compress (h : TwoEighty.Five A B f g u J) (hj : J ≠ 0)
    (hu : U.natDegree ≤ 21) (hv : X^2 ∣ N) (he : theta 3 2 A N = C (-3*J)*(X*U)) :
    ∃ s V W k, Tail f U s V W u J k := by
  have hn := wedge_degree h.da hu he
  have hh := wedge_reverse h.da hu hn he
  rw [h.small.eqn] at hh
  obtain ⟨s,hs⟩ := jet_exists (f := f) 3 11 (by decide : 0 < 2) h.jet.base
  obtain ⟨F,V,k,hF,hd,hV,W,hW⟩ := hs.resonance (by decide : 7 ≤ 11)
    (by decide : 0 < 4) (pow_ne_zero 4 h.unit) (wedge_small hn hv)
    (by rw [hh]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  refine ⟨s,V,W,k,hs,?_,?_,hs.tail hV hW⟩
  · intro i hi
    have hr := congrArg (fun p : K[X] => p.coeff (i+7)) hV
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i+7),
      coeff_C_mul,coeff_X_pow_mul,zero_sub,← neg_mul] at hr
    exact hr.symm
  have hx : 3*J ≠ 0 := mul_ne_zero (by norm_num) hj
  rw [hF,show expand K 4 F = C 1*expand K 4 F by simp,theta_expanded,hW,
    map_mul (expand K 4),map_pow (expand K 4),expand_X,← pow_mul] at hh
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hx) (pow_ne_zero 28 X_ne_zero))
  rw [mul_assoc,← hh,show C (u^4*1*↑(4:ℕ)) = C (3*J)*C (4*u^4/(3*J)) by
    rw [← map_mul,mul_div_cancel₀ _ hx]; norm_num; ring]
  rw [show 4*7 = 28 by rfl]
  ring

theorem Tail.top (h : Tail f U s V W u J k) (hj : J ≠ 0) :
    3*J*U.coeff 21 = -56*u^4*V.coeff 0 := by
  have hh := h.difference.coeff (by decide : 0 < 4)
  have h₀ := h.series.base
  norm_num [theta_eq,coeff_zero_eq_eval_zero,h₀] at hh
  have he := congrArg (fun p : K[X] => p.coeff 0) h.reflected
  rw [coeff_reflect,revAt_le (by decide),Nat.sub_zero,coeff_C_mul,
    coeff_expand (by decide),ite_eq_left (dvd_zero _),Nat.zero_div,coeff_zero_eq_eval_zero,hh] at he
  rw [he,coeff_zero_eq_eval_zero]
  field_simp
  ring

end J2.FivePair
