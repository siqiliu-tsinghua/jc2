module

public import J2.SevenTen.Generator

/-! # The integral resonance and the remaining direction at order two -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}

def correction (a : K) (f k : K[X]) :=
  C (11*a^2)*low 32 (f^2*Formal.first k)

def direction (k : K[X]) := 98*k-70*GD.radial k

theorem correction_le (a : K) (f k : K[X]) : (correction a f k).natDegree ≤ 31 :=
  (natDegree_C_mul_le ..).trans (low_degree ..)

theorem distribute (G B D k : K[X]) (a : K) :
    flow 10 1 10 219 G k =
      flow 10 1 10 219 (G-C a*(B-D)) k +
      C a*(flow 10 1 10 219 B k-flow 10 1 10 219 D k) := by
  simp only [flow,axisY,GD.radial,map_sub,derivative_C_mul]
  ring

theorem cancel_product (k U : K[X]) :
    flow 10 1 10 219 (k^10*U) k = -(k^11*axisY 119 U) := by
  rw [flow,axisY,axisY,axisY,GD.radial,GD.radial,GD.radial,derivative_mul,derivative_pow,C_eq_natCast]
  norm_num
  ring

theorem second_formula (hf : Agree 36 f (k^5)) (hh : H = C a*low 16 (k^11)) :
    Agree 36 (v H G k) (C (11*a^2)*Formal.second f k +
      flow 10 1 10 219 (G-correction a f k) k) := by
  have h₀ : Agree 36 (f^2*Formal.first k) (k^10*Formal.first k) := by
    rw [show k^10 = (k^5)^2 by rw [← pow_mul]]
    exact (hf.pow _).mul (.refl _)
  rw [v,distribute G (f^2*Formal.first k) (Formal.part f k) k (11*a^2)]
  have h₁ := flow_agree 10 1 10 219 h₀ (Agree.refl k)
  rw [cancel_product] at h₁
  refine (Agree.add (.refl _) (Agree.add (.refl _) (Agree.mul (.refl _) (h₁.sub (.refl _))))).trans ?_
  apply Agree.of_coeff
  intro i _
  apply congrArg (fun p : K[X] => p.coeff i)
  rw [hh,first_formula]
  simp only [Formal.second,Formal.mix,correction,Formal.part,low,flow,axisY,GD.radial,
    derivative_C_mul,map_intCast,map_pow,map_mul,map_ofNat]
  push_cast
  ring

theorem small_jet (hf : Agree 36 f (k^5)) (W : K[X]) :
    Agree 36 (flow 10 5 50 219 W f) (5*k^4*flow 10 1 10 219 W k) := by
  have he : 5*k^4*flow 10 1 10 219 W k = flow 10 5 50 219 W (k^5) := by
    simp only [flow,axisY,GD.radial,derivative_pow,C_eq_natCast]
    norm_num
    ring
  rw [he]
  exact flow_agree _ _ _ _ (.refl _) hf

theorem residual [CharZero K] (hf : Agree 36 f (k^5)) (hf₀ : f.coeff 0 = 1)
    (hd : f.natDegree = 7) (hg : G.natDegree ≤ 31)
    (hh : H = C a*low 16 (k^11)) (hv : X^31 ∣ v H G k) :
    ∃ r c : K, G-correction a f k = C r*X^31+C c*(X^17*f^2) := by
  let W := G-correction a f k
  have he : X^31 ∣ flow 10 1 10 219 W k := by
    have hz := ((second_formula (G := G) hf hh).symm.lower (by decide : 31 ≤ 36)).dvd hv
    exact (dvd_add_right (dvd_mul_of_dvd_right
      ((pow_dvd_pow X (by decide : 31 ≤ 32)).trans (second_order f k)) _)).mp hz
  have he' := ((small_jet hf W).lower (by decide : 31 ≤ 36)).dvd (dvd_mul_of_dvd_right he _)
  rw [show flow 10 5 50 219 W f = -7*shifted 10 5 17 f W by
    unfold flow axisY shifted GD.theta
    push_cast
    ring] at he'
  have hdv := (xpow_cancel (f := (-7:K[X])) (by norm_num)).mp he'
  exact shifted_integral (m := 2) (h := 17) (n := 5) (by decide) (hf₀.trans_ne one_ne_zero) hdv
    (by omega) ((natDegree_sub_le ..).trans (max_le hg (correction_le ..)))

theorem removed (hf : Agree 36 f (k^5)) (r c : K) :
    Agree 36 (flow 10 1 10 219 (C r*X^31+C c*(X^17*f^2)) k) (C r*X^31*direction k) := by
  have hh := (Agree.refl (C r*X^31)).add
    ((Agree.refl (C c)).mul ((Agree.refl (X^17)).mul (hf.pow 2)))
  rw [← pow_mul] at hh
  refine (flow_agree 10 1 10 219 hh (.refl k)).trans ?_
  have he : flow 10 1 10 219 (C r*X^31+C c*(X^17*k^10)) k = C r*X^31*direction k := by
    simp only [flow,axisY,direction,GD.radial,map_add,derivative_mul,derivative_pow,map_natCast]
    norm_num
    ring
  rw [he]
  exact Agree.refl _

end J2.SevenTen.Grid
