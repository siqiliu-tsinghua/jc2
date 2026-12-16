module

public import J2.IntegralTwo.Root
public import J2.IntegralAxis.Tail

/-! # A missing square-root tail would make the angular pair an exact power -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

variable {f g z e φ ψ : Polynomial K}

theorem quintic (φ ψ : K[X]) :
    8*φ^5-(15*ψ*(φ^2)^2-10*ψ^3*φ^2+3*ψ^5) =
      (φ-ψ)^3*(8*φ^2+9*φ*ψ+3*ψ^2) := by ring

theorem Window.jet (h : Window f g φ s u a b) : Jet 5 2 27 f g := by
  have hz : φ.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero,h.base]
  refine ⟨by decide,?_,?_,?_⟩
  · rw [← coeff_zero_eq_eval_zero,h.square.coeff (by decide : 0 < 27),
      coeff_zero_eq_eval_zero,eval_pow,hz,one_pow]
  · rw [← coeff_zero_eq_eval_zero,h.fifth.coeff (by decide : 0 < 27),
      coeff_zero_eq_eval_zero,eval_pow,hz,one_pow]
  have hh := h.fifth.pow 2
  rw [← pow_mul,Nat.mul_comm 5 2,pow_mul] at hh
  exact hh.trans (h.square.pow 5).symm

variable [CharZero K]

theorem Window.gap (h : Window f g φ s u a b)
    (h₅ : φ.coeff 5 = 0) (h₆ : φ.coeff 6 = 0) (h₇ : φ.coeff 7 = 0) : False := by
  let ψ := initial 4 φ
  have hd : ψ.natDegree ≤ 4 := initial_degree _ _
  have he : Agree 8 φ ψ := by
    apply Agree.of_coeff
    intro i hi
    by_cases hl : i < 5
    · exact (initial_agree φ 4).coeff hl
    rw [coeff_eq_zero_of_natDegree_lt (by omega : ψ.natDegree < i)]
    rcases (show i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl|rfl|rfl <;> assumption
  have hc := ((Agree.refl 8).mul h.fifth).sub ((((Agree.refl (15*ψ)).mul
    (h.square.pow 2)).sub ((Agree.refl (10*ψ^3)).mul h.square)).add (Agree.refl (3*ψ^5)))
  rw [quintic] at hc
  have ht : X^24 ∣ 8*g-(15*ψ*f^2-10*ψ^3*f+3*ψ^5) := by
    apply (hc.lower (by decide : 24 ≤ 27)).dvd
    rw [show 24 = 8*3 by decide,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd he 3) _
  have hz := eq_zero_of_dvd_of_natDegree_lt ht (by
    have := h.df
    have := h.dg
    rw [natDegree_X_pow]
    compute_degree
    omega)
  have hv : φ.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero,h.base]
  have hw : ψ.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero,← he.coeff (by decide : 0 < 8),h.base]
  have hn : (8*φ^2+9*φ*ψ+3*ψ^2).eval 0 ≠ 0 := by norm_num [hv,hw]
  unfold Agree at hc
  rw [hz,zero_sub,dvd_neg,mul_comm,xpow_cancel hn] at hc
  obtain ⟨T,hT⟩ := he
  rw [hT,mul_pow,← pow_mul,show 27 = 8*3+3 by decide,pow_add,
    mul_dvd_mul_iff_left (by simp : (X:K[X])^(8*3) ≠ 0)] at hc
  have hx := X_dvd_iff.mp (dvd_trans (dvd_pow_self X (by decide : 3 ≠ 0)) hc)
  rw [coeff_zero_eq_eval_zero,eval_pow] at hx
  have ht' : Agree 9 φ ψ := by
    rw [Agree,hT,show 9 = 8+1 by decide,pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]; exact eq_zero_of_pow_eq_zero hx))
  have hf := (h.square.lower (by decide : 9 ≤ 27)).trans (ht'.pow 2)
  have hfe := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hf (by
    have := h.df
    rw [natDegree_X_pow]; compute_degree; omega))
  rw [hfe] at hz
  have hg : g = ψ^5 := by
    apply mul_left_cancel₀ (by norm_num : (8:K[X]) ≠ 0)
    linear_combination hz
  obtain ⟨j,hj,hθ⟩ := h.source
  apply mul_ne_zero (C_ne_zero.mpr hj) (pow_ne_zero 27 (X_ne_zero (R := K)))
  rw [← hθ,hg,hfe,GD.theta_eq]
  norm_num [derivative_pow,map_ofNat]
  ring

end J2.IntegralTwo
