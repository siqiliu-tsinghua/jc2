module

public import J2.IntegralTwo.Mirror

/-! # A simultaneous quadratic and quintic jet with a second-order recurrence -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}

variable {f g z e φ ψ : Polynomial K}

theorem square_spin (s u : K) (φ : K[X]) :
    spin 8 0 s u (φ^2) = 2*(φ*spin 4 0 s u φ) := by
  rw [pow_two,spin_mul 4 4 0 0]
  ring

theorem twice (s u : K) (φ : K[X]) :
    spin 8 4 s u (spin 8 0 s u (φ^2)) =
    2*(spin 4 0 s u φ^2+φ*spin 4 4 s u (spin 4 0 s u φ)) := by
  rw [square_spin,← Nat.cast_ofNat (R := K[X]) (n := 2),spin_nat,spin_mul 4 4 0 4,
    Nat.cast_ofNat,pow_two]

variable [CharZero K]

theorem Data.difference (h : Data A B H j s u a b d) (hv : φ.eval 0 = 1)
    (he : Agree 8 (reflect 8 A) (φ^2)) :
    Agree 8 (spin 4 4 s u (spin 4 0 s u φ)+spin 4 0 a b φ) 0 := by
  obtain ⟨h₁,h₂⟩ := h.mirror
  have hw := (((Agree.refl 4).mul he).mul (Agree.refl (reflect 8 H))).symm.trans
    (h₁.trans ((spin_congr he 8 0 s u).pow 2))
  have hr := h₂.trans ((spin_congr (spin_congr he 8 0 s u) 8 4 s u).add
    (spin_congr he 8 0 a b))
  rw [square_spin] at hw
  rw [twice,square_spin] at hr
  apply cancel_jet (f := 4*φ^3) (by simp [hv])
  unfold Agree at hw hr ⊢
  convert dvd_sub hw (dvd_mul_of_dvd_right hr (2*φ^2)) using 1
  ring

theorem Data.jet (h : Data A B H j s u a b d) (ha : A.Monic) (hb : B.Monic) :
    Jet 5 2 27 (reflect 8 A) (reflect 20 B) ∧
    GD.theta 5 2 (reflect 8 A) (reflect 20 B) = C j*X^27 := by
  have hv := GD.reflect_theta h.degA.le h.degB.le (m := 5) (n := 2) (by decide)
  replace hv := congrArg Neg.neg hv
  rw [← reflect_neg,← br_theta,h.angle,mul_comm X,
    ← pow_one X,reflect_C_mul_X_pow,revAt_le (by decide),neg_neg] at hv
  refine ⟨?_,hv.symm⟩
  have hf : (reflect 8 A).eval 0 = 1 := by rw [← h.degA]; exact reverse_origin ha
  have hg : (reflect 20 B).eval 0 = 1 := by rw [← h.degB]; exact reverse_origin hb
  apply (jet_iff (by decide : 0 < 2) hf hg).mpr
  rw [← hv]
  exact dvd_mul_left _ _

structure Window (f g φ : K[X]) (s u a b : K) : Prop where
  df : f.natDegree ≤ 8
  dg : g.natDegree ≤ 20
  base : φ.coeff 0 = 1
  center : φ.coeff 1 = 0
  square : Agree 27 f (φ^2)
  fifth : Agree 27 g (φ^5)
  source : ∃ j : K, j ≠ 0 ∧ GD.theta 5 2 f g = C j*X^27
  motion : s ≠ 0 ∨ u ≠ 0
  recurrence : Agree 8 (spin 4 4 s u (spin 4 0 s u φ)+spin 4 0 a b φ) 0

theorem Data.window (h : Data A B H j s u a b d) :
    ∃ (f g φ : K[X]) (s u a b : K), Window f g φ s u a b := by
  obtain ⟨A,B,H,j,s,u,a,b,d,h,ha,hb,hz⟩ := h.normalize
  obtain ⟨hj,ht⟩ := h.jet ha hb
  obtain ⟨φ,hφ⟩ := jet_exists 1 27 (by decide : 0 < 2) hj.base
  have he := hφ.congr.symm
  rw [pow_one] at he
  refine ⟨_,_,φ,s,u,a,b,natDegree_reflect_le.trans (max_le le_rfl h.degA.le),
    natDegree_reflect_le.trans (max_le le_rfl h.degB.le),
    by rw [coeff_zero_eq_eval_zero,hφ.value],?_,he,?_,⟨j,h.jn,ht⟩,
    h.motion,h.difference hφ.value (he.lower (by decide))⟩
  · have h₁ := hφ.first_coeff (by decide)
    rw [coeff_reflect,revAt_le (by decide),hz,mul_zero,Nat.cast_ofNat] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  have h₅ : Jet 5 2 27 (reflect 8 A) (φ^5) := by
    refine ⟨by decide,hj.base,by rw [eval_pow,hφ.value,one_pow],?_⟩
    rw [← pow_mul,Nat.mul_comm 5 2,pow_mul]
    exact he.symm.pow 5
  exact Agree.of_coeff (hj.unique h₅)

end J2.IntegralTwo
