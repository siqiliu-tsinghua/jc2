module

public import J2.SevenPairs.Frames

/-! # The far frame forces a quadratic cube modulo a sextic binomial -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

variable [CharP K 17]

theorem Far.shape (h : Far f g) :
    ∃ a : K, a ≠ 0 ∧ f = X*(X^6+C a) := by
  obtain ⟨b,hb,rfl⟩ := h.mono
  obtain ⟨c,he⟩ := h.source
  have ht : C b*(3*GD.radial f-20*f) = C c*X^7 := by
    apply mul_left_cancel₀ (pow_ne_zero 10 (X_ne_zero (R := K)))
    rw [cross,derivative_C_mul,derivative_pow,derivative_X] at he
    unfold GD.radial
    norm_num only [Nat.reduceSub,Nat.cast_ofNat, mul_one, map_ofNat] at he
    linear_combination X*he
  have low (i : ℕ) (hi : i < 7) (hn : f.coeff i ≠ 0) : i = 1 := by
    have hh := congrArg (fun p : K[X] => p.coeff i) ht
    rw [coeff_C_mul,coeff_C_mul_X_pow,ite_eq_right hi.ne,coeff_sub,coeff_ofNat_mul,
      radial_coeff,coeff_ofNat_mul,mul_eq_zero] at hh
    have hu : (↑(3*i:ℕ):K) = ↑(20:ℕ) := by
      apply mul_right_cancel₀ hn
      push_cast
      linear_combination hh.resolve_left hb
    have := (CharP.natCast_eq_natCast K 17).mp hu
    interval_cases i <;> first | rfl | exact absurd this (by decide)
  obtain ⟨i,hi,hi'⟩ := h.lower
  obtain rfl := low i hi hi'
  refine ⟨_,hi',?_⟩
  rw [mul_add,← pow_succ',mul_comm X]
  ext j
  rw [coeff_add,coeff_X_pow,coeff_C_mul_X]
  by_cases hj : j = 7
  · subst j; simp [h.top]
  by_cases h₁ : j = 1
  · simp [h₁]
  simp only [ite_eq_right hj,ite_eq_right h₁,add_zero]
  rcases lt_or_gt_of_ne hj with ht|ht
  · by_contra hh
    exact h₁ (low j ht hh)
  exact coeff_eq_zero_of_natDegree_lt (h.df.trans_lt ht)

omit [CharP K 17] in
theorem six_degree (a : K) : (X^6+C a).natDegree = 6 := by
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow,natDegree_C]; decide),
    natDegree_X_pow]

/-- A quadratic cannot cube to a nontrivial linear monomial modulo a sextic
binomial. The Euler derivative cancels the sixth power. -/
theorem cube_sextic (ha : a ≠ 0) (hd : f.natDegree ≤ 2)
    (hh : X^6+C a ∣ f^3-C v*X) : v = 0 ∧ f = 0 := by
  obtain ⟨p,hp⟩ := hh
  have hu : p.natDegree = 0 := by
    by_cases hn : p = 0
    · simp [hn]
    have hm := natDegree_sub_le (f^3) (C v*X)
    rw [hp,natDegree_mul (ne_zero_of_natDegree_gt (show 0 < (X^6+C a).natDegree by
      rw [six_degree]; decide)) hn,six_degree,natDegree_pow] at hm
    have h₀ := natDegree_C_mul_le v (X:K[X])
    rw [natDegree_X] at h₀
    omega
  let b := p.coeff 0
  rw [eq_C_of_natDegree_eq_zero hu] at hp
  change f^3-C v*X = _*C b at hp
  have ht := congrArg derivative hp
  rw [map_sub,derivative_pow,derivative_C_mul,derivative_X,derivative_mul,map_add,
    derivative_C,derivative_pow,derivative_X,derivative_C] at ht
  norm_num only [Nat.reduceSub,Nat.cast_ofNat,mul_one,zero_mul,mul_zero,add_zero,map_ofNat] at ht
  have he : f^2*(6*f-3*X*derivative f) = 5*C v*X+6*C a*C b := by
    linear_combination 6*hp-X*ht
  have h₅ : (5:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 5) (by decide)
  have h₆ : (6:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 6) (by decide)
  have h₀ : f.natDegree = 0 := by
    by_contra h
    have ht : (5*C v*X+6*C a*C b).natDegree ≤ 1 := by
      rw [show (5:K[X]) = C 5 by rw [map_ofNat],show (6:K[X]) = C 6 by rw [map_ofNat],← map_mul,← map_mul,← map_mul]
      exact (natDegree_add_le ..).trans (max_le (natDegree_C_mul_le .. |>.trans natDegree_X.le)
        (by rw [natDegree_C]; decide))
    have hz := eq_zero_of_dvd_of_natDegree_lt (show f^2 ∣ _ from ⟨_,he.symm⟩)
      (ht.trans_lt (by rw [natDegree_pow]; omega))
    have hi := congrArg (fun u : K[X] => u.coeff 1) hz
    have hj := congrArg (fun u : K[X] => u.coeff 0) hz
    simp [coeff_ofNat_mul,h₅] at hi
    simp [coeff_ofNat_mul,h₆,ha] at hj
    rw [hi,hj,map_zero,zero_mul,mul_zero,sub_zero] at hp
    exact h (by rw [eq_zero_of_pow_eq_zero hp,natDegree_zero])
  rw [eq_C_of_natDegree_eq_zero h₀] at hp
  have hb := congrArg (fun q : K[X] => q.coeff 6) hp
  rw [← map_pow,mul_comm _ (C b),coeff_C_mul,coeff_add,coeff_X_pow,coeff_C,
    coeff_sub,coeff_C,coeff_C_mul_X] at hb
  simp at hb
  rw [show b = 0 from hb.symm,map_zero (C (R := K)),mul_zero] at hp
  have hv := congrArg (fun q : K[X] => q.coeff 1) hp
  rw [← map_pow,coeff_sub,coeff_C,coeff_C_mul_X,coeff_zero] at hv
  simp at hv
  rw [hv,map_zero (C (R := K)),zero_mul,sub_zero] at hp
  exact ⟨hv,(eq_C_of_natDegree_eq_zero h₀).trans (eq_zero_of_pow_eq_zero hp)⟩

theorem Far.impossible (h : Far f g) : False := by
  obtain ⟨a,ha,he⟩ := h.shape
  obtain ⟨b,hb,hb'⟩ := h.mono
  obtain ⟨E,v,hE,hv,hd⟩ := h.cube
  rw [he,hb'] at hd
  have hx : X ∣ E := by
    have he' := dvd_iff_isRoot.mp (show X-C (0:K) ∣ C v*(C b*X^10)-E^3 by
      rw [map_zero,sub_zero]; exact (dvd_mul_right ..).trans hd)
    rw [IsRoot,eval_sub,eval_mul,eval_mul,eval_pow,eval_X,zero_pow (by decide),mul_zero,
      mul_zero,eval_pow,zero_sub,neg_eq_zero] at he'
    exact X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,eq_zero_of_pow_eq_zero he'])
  obtain ⟨T,rfl⟩ := hx
  have dt : T.natDegree ≤ 2 := by
    by_cases ht : T = 0
    · simp [ht]
    rw [natDegree_mul X_ne_zero ht,natDegree_X] at hE
    omega
  have hc := Residue.coprime_linear (v := X^6+C a) (z := 0) (by simp [ha])
  rw [map_zero,sub_zero] at hc
  have hh : X^6+C a ∣ T^3-C (-(v*b*a))*X := by
    apply hc.symm.pow_right.dvd_of_dvd_mul_left (y := X^3)
    obtain ⟨S,hS⟩ := hd
    refine ⟨C v*C b*X^4-X*S,?_⟩
    rw [map_neg,map_mul,map_mul]
    linear_combination -hS
  obtain ⟨hw,hT⟩ := cube_sextic ha dt hh
  rcases hv with hv|hv
  · exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hv hb) ha)) hw
  exact hv (by rw [hT,mul_zero])

end J2.SevenPairs
