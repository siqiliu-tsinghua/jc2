module

public import J2.Nineteen380.Mirror

/-! # The degree six square root and its twenty-term jet -/

@[expose] public section
noncomputable section
namespace J2.Nineteen380
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] {P Q H₀ : Plane K} {J j h s u a b c d r t z : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {f g φ : Polynomial K}

theorem square_spin (s u : K) (φ : K[X]) :
    spin 6 0 s u (φ^2) = 2*(φ*spin 3 0 s u φ) := by
  rw [pow_two,spin_mul 3 3 0 0]
  ring

theorem twice (s u : K) (φ : K[X]) :
    spin 6 3 s u (spin 6 0 s u (φ^2)) =
    2*(spin 3 0 s u φ^2+φ*spin 3 3 s u (spin 3 0 s u φ)) := by
  rw [square_spin,← Nat.cast_ofNat (R := K[X]) (n := 2),spin_nat,spin_mul 3 3 0 3,
    Nat.cast_ofNat,pow_two]

variable [CharZero K]

theorem Motion.difference (h : Motion A B H j s u a b d) (hv : φ.eval 0 = 1)
    (he : Agree 6 (reflect 6 A) (φ^2)) :
    Agree 6 (spin 3 3 s u (spin 3 0 s u φ)+spin 3 0 a b φ) 0 := by
  obtain ⟨h₁,h₂⟩ := h.mirror
  have hw := (((Agree.refl 4).mul he).mul (Agree.refl (reflect 6 H))).symm.trans
    (h₁.trans ((spin_congr he 6 0 s u).pow 2))
  have hr := h₂.trans ((spin_congr (spin_congr he 6 0 s u) 6 3 s u).add
    (spin_congr he 6 0 a b))
  rw [square_spin] at hw
  rw [twice,square_spin] at hr
  apply cancel_jet (f := 4*φ^3) (by simp [hv])
  unfold Agree at hw hr ⊢
  convert dvd_sub hw (dvd_mul_of_dvd_right hr (2*φ^2)) using 1
  ring

theorem Motion.jet (h : Motion A B H j s u a b d) (ha : A.Monic) (hb : B.Monic) :
    Jet 5 2 20 (reflect 6 A) (reflect 15 B) ∧
    GD.theta 5 2 (reflect 6 A) (reflect 15 B) = C j*X^20 := by
  have hv := GD.reflect_theta h.degA.le h.degB.le (m := 5) (n := 2) (by decide)
  replace hv := congrArg Neg.neg hv
  rw [← reflect_neg,← br_theta,h.angle,mul_comm X,
    ← pow_one X,reflect_C_mul_X_pow,revAt_le (by decide),neg_neg] at hv
  refine ⟨?_,hv.symm⟩
  have hf : (reflect 6 A).eval 0 = 1 := by rw [← h.degA]; exact reverse_origin ha
  have hg : (reflect 15 B).eval 0 = 1 := by rw [← h.degB]; exact reverse_origin hb
  apply (jet_iff (by decide : 0 < 2) hf hg).mpr
  rw [← hv]
  exact dvd_mul_left _ _

structure Window (f g φ : K[X]) (s u a b : K) : Prop where
  df : f.natDegree ≤ 6
  dg : g.natDegree ≤ 15
  base : φ.coeff 0 = 1
  center : φ.coeff 1 = 0
  square : Agree 20 f (φ^2)
  fifth : Agree 20 g (φ^5)
  source : ∃ j : K, j ≠ 0 ∧ GD.theta 5 2 f g = C j*X^20
  motion : u = 0 → s ≠ 0 ∧ f.coeff 2 ≠ 0
  recurrence : Agree 6 (spin 3 3 s u (spin 3 0 s u φ)+spin 3 0 a b φ) 0

theorem Motion.window (h : Motion A B H j s u a b d) :
    ∃ (f g φ : K[X]) (s u a b : K), Window f g φ s u a b := by
  obtain ⟨A,B,H,j,s,u,a,b,d,h,ha,hb,hz⟩ := h.normalize
  obtain ⟨hj,ht⟩ := h.jet ha hb
  obtain ⟨φ,hφ⟩ := jet_exists 1 20 (by decide : 0 < 2) hj.base
  have he := hφ.congr.symm
  rw [pow_one] at he
  refine ⟨_,_,φ,s,u,a,b,natDegree_reflect_le.trans (max_le le_rfl h.degA.le),
    natDegree_reflect_le.trans (max_le le_rfl h.degB.le),
    by rw [coeff_zero_eq_eval_zero,hφ.value],?_,he,?_,⟨j,h.jn,ht⟩,
    ?_,h.difference hφ.value (he.lower (by decide))⟩
  · have h₁ := hφ.first_coeff (by decide)
    rw [coeff_reflect,revAt_le (by decide),hz,mul_zero,Nat.cast_ofNat] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  · have h₅ : Jet 5 2 20 (reflect 6 A) (φ^5) := by
      refine ⟨by decide,hj.base,by rw [eval_pow,hφ.value,one_pow],?_⟩
      rw [← pow_mul,Nat.mul_comm 5 2,pow_mul]
      exact he.symm.pow 5
    exact Agree.of_coeff (hj.unique h₅)
  intro hu
  constructor
  · intro hs
    have hd := h.degree
    simp [hu,hs,flow] at hd
  · intro hf
    rw [coeff_reflect,revAt_le (by decide)] at hf
    norm_num at hf
    have hd := h.degree
    apply hd.not_ge
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_flow,hu]
    by_cases hh : n ≤ 6
    · interval_cases n <;> norm_num [hf,hz]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [h.degA];omega : A.natDegree < n)]
    ring

end J2.Nineteen380
