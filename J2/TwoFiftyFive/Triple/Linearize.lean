module

public import J2.TwoFiftyFive.Triple.Quartic

/-! # The third-order obstruction in the exceptional quartic system -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial

variable {R : Type*} [CommRing R] [CharP R 11] {t z a b c d e f g h u : R}

set_option maxHeartbeats 2000000 in
/-- Compare the true coefficients with their quadratic approximation in
a quotient where the errors are all multiples of one infinitesimal z. -/
theorem clock_linear (hc : IsUnit c) (ht : t^4 = 0) (hz : z^2 = 0) (hm : z*t = 0)
    (hw : Equations (5*c*t^2+z*a) (3*c*t+z*b) c (z*d) (z*e) (7*c*t^2+z*f)
      (2*c*t+z*g) (8*c+z*h) t u) :
    z*a = 0 ∧ z*b = 0 ∧ z*d = 3*c*t^3 ∧ z*e = 4*c*t^3 ∧ z*f = 0 ∧ z*g = 0 ∧ z*h = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hw
  have hf : z*f = 0 := by
    apply hc.mul_right_inj.mp
    clear h₁ h₃ h₄ h₅ h₇
    grind only
  have ha : z*a = 0 := by
    clear h₀ h₁ h₂ h₃ h₄ h₅ h₇
    grind only
  have hg : z*g = 0 := by
    apply hc.mul_right_inj.mp
    clear h₂ h₃ h₄ h₆ h₇
    grind only
  have hb : z*b = 0 := by
    clear h₀ h₁ h₂ h₃ h₄ h₆ h₇
    grind only
  have hd : z*d = 3*c*t^3 := by
    apply hc.mul_right_inj.mp
    clear h₁ h₂ h₄ h₅ h₆
    grind only
  refine ⟨ha,hb,hd,?_,hf,hg,?_⟩
  · clear h₀ h₁ h₂ h₃ h₄ h₅ h₆
    grind only
  · clear h₀ h₁ h₂ h₃ h₅ h₆ h₇
    grind only

def liftQuot (x c t w : R) :=
  3*t^2*x^10+(t+2*w)*x^9+5*x^8+3*c*t^3*x^7+c*t^2*x^6+
  (-3*c*t-2*c*w)*x^5-5*c*x^4-4*c^2*t^3*x^3-2*c^2*t^2*x^2+
  (-4*c^2*t+2*c^2*w)*x+5*c^2

set_option maxHeartbeats 3000000 in
theorem phase_expansion (x c t w : R) (ht : t^4 = 0) (hw : w^2 = 0) (hm : w*t = 0) :
    (1+(4*t+w)*x)^7*(4*x^3+2*(5*c*t^2)*x+3*c*t)^2*(x+3*c*t^3)^6*(1+t*x)^3 =
    (x^4+5*c*t^2*x^2+3*c*t*x+c)*liftQuot x c t w + (-3*c^3*t^3*x^3-2*c^3*w*x-5*c^3) := by
  have h₁ : (1+(4*t+w)*x)^7*(1+t*x)^3 = 5*t^2*x^2-2*t*x-4*w*x+1 := by grind only
  have h₂ : (x+3*c*t^3)^6 = x^6+18*c*t^3*x^5 := by grind only
  rw [h₂, mul_right_comm _ _ ((1+t*x)^3), mul_right_comm _ _ ((1+t*x)^3), h₁]
  unfold liftQuot
  clear h₁ h₂
  grind only

def liftedPhase (T D : Polynomial R) (r t : R) :=
  (1+C r*X)^7*(derivative T)^2*D^6*cubicShift t

omit [CharP R 11] in
theorem cubic_zero {T : Polynomial R} (hm : T.Monic) (hn : T.natDegree = 4)
    {a b c : R} (hd : T ∣ C a*X^3 + C b*X^1 + C c) : a = 0 ∧ b = 0 := by
  have he : C a*X^3 + C b*X^1 + C c = 0 := by
    by_contra h
    have h₀ := hm.natDegree_le_of_dvd h hd
    rw [hn] at h₀
    have h₁ := (natDegree_add_le ..).trans (max_le_max
      ((natDegree_add_le ..).trans (max_le_max (natDegree_C_mul_X_pow_le a 3)
        (natDegree_C_mul_X_pow_le b 1))) (le_of_eq (natDegree_C (R := R) c)))
    exact absurd (h₀.trans h₁) (by decide)
  have h (i : ℕ) := congrArg (fun f : Polynomial R => f.coeff i) he
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at h
  exact ⟨by simpa using h 3, by simpa using h 1⟩

theorem phase_linear {w v : R} {T : Polynomial R}
    (hc : IsUnit c) (ht : t^4 = 0) (hw : w^2 = 0) (hwt : w*t = 0)
    (hm : T.Monic) (hn : T.natDegree = 4) (he : T = quart (5*c*t^2) (3*c*t) c 0)
    (hp : T ∣ liftedPhase T (X+C (3*c*t^3)) (4*t+w) t-C v) :
    t^3 = 0 ∧ w = 0 := by
  have hq : liftedPhase T (X+C (3*c*t^3)) (4*t+w) t-C v =
      T*liftQuot X (C c) (C t) (C w) +
        (C (-3*c^3*t^3)*X^3 + C (-2*c^3*w)*X^1 + C (-5*c^3-v)) := by
    have h := phase_expansion X (C c) (C t) (C w)
      (by rw [← map_pow,ht,map_zero]) (by rw [← map_pow,hw,map_zero])
      (by rw [← map_mul,hwt,map_zero])
    rw [liftedPhase,he,deriv_quart]
    simp only [quart,cubicShift,map_mul,map_pow,map_ofNat,map_add,map_sub,map_neg,map_zero,
      zero_mul,add_zero,mul_zero]
    rw [h]
    ring
  rw [hq,dvd_add_right (dvd_mul_right ..)] at hp
  obtain ⟨ha,hb⟩ := cubic_zero hm hn hp
  have hc₃ := hc.pow 3
  constructor <;> apply hc₃.mul_right_inj.mp <;> grind only

def errors (a b c d e f g h r t : R) : List R :=
  [t^3, a-5*c*t^2, b-3*c*t, d, e, f-7*c*t^2, g-2*c*t, h-8*c, r-4*t]

structure Lift (a b c d e f g h r t : R) : Prop where
  unit : IsUnit c
  monic : (quart a b c 0).Monic
  degree : (quart a b c 0).natDegree = 4
  clock : ∃ u, bracket (quart a b c 0) (X+C d) 1 (quart f g h e)*cubicShift t = C u
  phase : ∃ v, quart a b c 0 ∣ liftedPhase (quart a b c 0) (X+C d) r t-C v

theorem Lift.vanish {r : R} (hl : Lift a b c d e f g h r t)
    (ht : t^4 = 0) (hz : z^2 = 0) (hm : z*t = 0)
    (he : ∀ x ∈ errors a b c d e f g h r t, z ∣ x) :
    ∀ x ∈ errors a b c d e f g h r t, x = 0 := by
  simp only [errors,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at he ⊢
  obtain ⟨_,⟨A,ha⟩,⟨B,hb⟩,⟨D,hd⟩,⟨E,he⟩,⟨F,hf⟩,⟨G,hg⟩,⟨H,hh⟩,⟨S,hr⟩⟩ := he
  obtain ⟨u,hw⟩ := hl.clock
  rw [sub_eq_iff_eq_add'.mp ha,sub_eq_iff_eq_add'.mp hb,hd,he,
    sub_eq_iff_eq_add'.mp hf,sub_eq_iff_eq_add'.mp hg,sub_eq_iff_eq_add'.mp hh] at hw
  obtain ⟨hA,hB,hD,hE,hF,hG,hH⟩ := clock_linear hl.unit ht hz hm (equations ht hw)
  rw [hA] at ha
  rw [hB] at hb
  obtain ⟨v,hv⟩ := hl.phase
  rw [hd,hD,sub_eq_iff_eq_add'.mp hr] at hv
  obtain ⟨ht',hr'⟩ := phase_linear hl.unit ht (by rw [mul_pow,hz,zero_mul])
    (by rw [mul_right_comm,hm,zero_mul]) hl.monic hl.degree
    (by rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb]) hv
  rw [hD,ht',mul_zero] at hd
  rw [hE,ht',mul_zero] at he
  exact ⟨ht',ha,hb,hd,he,hf.trans hF,hg.trans hG,hh.trans hH,hr.trans hr'⟩

end J2.TwoFiftyFive.Triple
