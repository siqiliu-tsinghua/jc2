module

public import J2.Eightfold.Lift

/-! # The exact square identity for every eightfold column with simple remaining roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Light
open Polynomial NinetyNine.Eight Double.Cubic

variable {K : Type*} [Field K] [CharZero K] {F : Family K}
  {A B D t u H G R : Polynomial K} {d J : K}

omit [CharZero K] in
theorem Cuts.restrict (h : Cuts H G A B u t) (hd : D ∣ H) : Cuts D G A B u t :=
  ⟨(pow_dvd_pow_of_dvd hd _).trans h.fourth,(pow_dvd_pow_of_dvd hd _).trans h.third,
   (pow_dvd_pow_of_dvd hd _).trans h.second,(pow_dvd_pow_of_dvd hd _).trans h.zero⟩

omit [CharZero K] in
theorem power_equation (hl : F.poly^7 = u*D)
    (hr : 4*R = (u*(A+3*t^2))^2) (hs : u^3-3*R = C d*s F^4) :
    4*u-3*(A+3*t^2)^2 = C (4*d)*X^4*F.poly^6*D^2 := by
  have hu := left_ne_zero_of_mul (hl ▸ pow_ne_zero 7 F.ne : u*D ≠ 0)
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  rw [show u^2*(C (4*d)*X^4*F.poly^6*D^2) = C (4*d)*X^4*F.poly^6*(u*D)^2 by ring,
    ← hl,map_mul,map_ofNat]
  unfold s at hs
  linear_combination 4*hs + 3*hr

omit [CharZero K] in
theorem power (hl : F.poly^7 = u*D) (ht : u^3*t = F.poly^22*H)
    (hr : 4*R = (u*(A+3*t^2))^2) (hs : u^3-3*R = C d*s F^4) :
    t = F.poly*D^3*H ∧ 4*u-3*(A+3*t^2)^2 = C (4*d)*X^4*F.poly^6*D^2 := by
  have hu := left_ne_zero_of_mul (hl ▸ pow_ne_zero 7 F.ne : u*D ≠ 0)
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 3 hu)
    rw [ht,show u^3*(F.poly*D^3*H) = F.poly*(u*D)^3*H by ring,← hl]
    ring
  · exact power_equation hl hr hs

theorem at_simple {z : K} (ho : F.poly.rootMultiplicity z = 1)
    (h : Cuts F.poly G A B u t) (hl : F.poly^7 = u*D)
    (he : t^3+A*t+B = 0) (hd : X-C z ∣ D) (hv : (X-C z)^4 ∣ t)
    (hu : 4*u-3*(A+3*t^2)^2 = C d*X^4*F.poly^6*D^2) : False := by
  have hm : X-C z ∣ F.poly := dvd_iff_isRoot.mpr ((rootMultiplicity_pos F.ne).mp (by omega))
  have hc : (X-C z)^8 ∣ 4*u-3*A^2 := by
    rw [show 4*u-3*A^2 = C d*X^4*F.poly^6*D^2+t^2*(18*A+27*t^2) by linear_combination hu]
    apply dvd_add
    · rw [show (8:ℕ) = 6+2 by decide,pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hm 6) _) (pow_dvd_pow_of_dvd hd 2)
    · rw [show (8:ℕ) = 4*2 by decide,pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hv 2) _
  have hh := eighth (h.restrict hm) hv he hc
  have hy := (le_rootMultiplicity_iff (pow_ne_zero 7 F.ne)).mpr
    (hh.trans (show u ∣ F.poly^7 by rw [hl]; exact dvd_mul_right _ _))
  rw [order_pow F.ne,ho] at hy
  omega

variable [IsAlgClosed K]

theorem exact_order (hF : F.Simple) (h : Cuts F.poly G A B u t) (hl : F.poly^7 = u*D)
    (he : t^3+A*t+B = 0) (ht : t = F.poly*D^3*H)
    (hu : 4*u-3*(A+3*t^2)^2 = C d*X^4*F.poly^6*D^2) : D.natDegree = 0 := by
  by_contra hn
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root D (degree_ne_of_natDegree_ne hn)
  have hf : F.poly.eval z = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 7)
    rw [← eval_pow,hl,eval_mul,hz.eq_zero,mul_zero]
  have hd := dvd_iff_isRoot.mpr hz
  have hm := dvd_iff_isRoot.mpr (show F.poly.IsRoot z from hf)
  have hv : (X-C z)^4 ∣ t := by
    rw [ht,show (4:ℕ) = 1+3 by decide,pow_add,pow_one]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hm (pow_dvd_pow_of_dvd hd 3)) _
  exact at_simple (hF.order hf) h hl he hd hv hu

theorem relation {U V P Q : Plane K} (hF : F.Simple) (hp : Scaled U P 2 F) (hq : Scaled V Q 3 F)
    (hj : jac U V = -(MvPolynomial.C J*y K)) (hd : 0 < F.poly.natDegree) (hn : J ≠ 0) :
    ∃ (f g : Polynomial K) (a b : K), a ≠ 0 ∧
      3*f^2 = C a*F.poly-C b*X^4 ∧ C J = -3*aux F.poly g ∧
      F.poly.natDegree+3*g.natDegree = 13 := by
  obtain ⟨S,T,L,M,h,c,h₀⟩ := small_lift hp hq hj
  obtain ⟨h₂,h₁,he⟩ := h.compare
  have hu : slice T 2 ≠ 0 := by
    intro hz
    simp [hz,ode,hn,F.ne] at he
  obtain ⟨d,hs⟩ := h.fourth_power h₂ h₁
  obtain ⟨t,hv,ht,hw,hr⟩ := factor hu h₂ h₁
  rw [hv,← mul_assoc (slice T 2^2),← pow_succ] at he
  obtain ⟨D,g,hl,_,hD,hg,hj',hdeg⟩ := product_shape hF hd hn he
  obtain ⟨ht',hu'⟩ := power hD hg hr hs
  have hd' := exact_order hF (recovered h.toBase hp h₀ hv hw) hD ht ht' hu'
  obtain ⟨H,f,hH,hf⟩ := fourth_divide hl (by omega) hD hr hs
  obtain ⟨a,ha⟩ := natDegree_eq_zero.mp hd'
  rw [← ha] at hH hf hl
  have ha' := C_ne_zero.mp hl
  refine ⟨f,g,4*a⁻¹,4*d*a^2,mul_ne_zero (by norm_num) (inv_ne_zero ha'),?_,hj',hdeg⟩
  rw [hH,map_mul,map_ofNat,← mul_assoc, mul_assoc 4 (C a⁻¹),← map_mul,
    inv_mul_cancel₀ ha',map_one,mul_one,map_mul,map_pow,hf]
  ring

end J2.Eightfold.Light
