module

public import J2.FivePairs.Scale

/-! # Reciprocal normalization of the second reduction to degrees four and two -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l p q : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z r : K}
  {i j k m n : ℕ}

theorem reverse_bound (hd : f.natDegree ≤ n) (hx : X^m ∣ f) (hm : m ≤ n) :
    (reflect n f).natDegree ≤ n-m := by
  have hh := natDegree_reflect_le (p := f) (N := n) |>.trans (max_le le_rfl hd)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : n < i
  · exact coeff_eq_zero_of_natDegree_lt (hh.trans_lt he)
  rw [coeff_reflect,revAt_le (by omega)]
  exact X_pow_dvd_iff.mp hx _ (by omega)

structure Small (f g : K[X]) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  fp : 0 < f.natDegree
  df : f.natDegree ≤ 4
  dg : g.natDegree ≤ 2
  source : theta 3 2 f g + 9*(f*g) = 9

variable [CharP K 17]

theorem Frame.full (h : Frame f g r) : g.coeff 12 ≠ 0 := by
  obtain ⟨c,hc⟩ := h.source
  have dg := h.dg
  have hn : c ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul] at hc
    have := degree_mod 17 (ne_zero_of_natDegree_gt (h.df.trans_gt (by decide : 0 < 5))) h.gn hc
    rw [h.df] at this
    have ht := natDegree_le_of_dvd h.second h.gn
    rw [natDegree_X_pow] at ht
    omega
  have ht := theta_le 3 2 f g
  rw [hc,natDegree_C_mul hn,natDegree_X_pow,h.df] at ht
  rw [← show g.natDegree = 12 by omega,coeff_natDegree,leadingCoeff_ne_zero]
  exact h.gn

theorem Frame.small (h : Frame f g r) : Small (reflect 5 f) (C (g.coeff 12)⁻¹*reflect 12 g) := by
  have hn := h.full
  refine ⟨by rw [coeff_reflect,revAt_le (by decide),Nat.sub_zero,h.top],
    by rw [coeff_C_mul,coeff_reflect,revAt_le (by decide),Nat.sub_zero,inv_mul_cancel₀ hn],
    ?_,reverse_bound h.df.le (m := 1) (by simpa using h.first) (by decide),
    (natDegree_C_mul_le ..).trans (reverse_bound h.dg h.second (by decide)),?_⟩
  · obtain ⟨i,hi,hv⟩ := h.lower
    apply lt_of_lt_of_le (show 0 < 5-i by omega)
    apply le_natDegree_of_ne_zero
    rw [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hi.le]
    exact hv
  obtain ⟨c,hc⟩ := h.source
  have he := reverse_theta h.df.le h.dg hc
  have ht := theta_top 3 2 f g
  have hg : g.natDegree = 12 := le_antisymm h.dg (le_natDegree_of_ne_zero hn)
  rw [h.df,hg,hc,coeff_C_mul_X_pow,ite_eq_left (by decide),← coeff_natDegree,
    ← coeff_natDegree,h.df,hg,h.top] at ht
  push_cast at ht
  rw [show c = -9*g.coeff 12 by linear_combination ht,map_mul,map_neg,map_ofNat] at he
  rw [theta_scale,theta]
  push_cast
  have hu : C (g.coeff 12)⁻¹*C (g.coeff 12) = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  linear_combination -C (g.coeff 12)⁻¹*he+9*hu

theorem Small.degrees (h : Small f g) : f.natDegree = 4 ∧ g.natDegree = 2 := by
  have ht := congrArg (fun p : K[X] => p.coeff (f.natDegree+g.natDegree)) h.source
  have h₁ := h.fp
  have h₂ := h.df
  have h₃ := h.dg
  simp only [coeff_add,theta_top,coeff_ofNat_mul,coeff_mul_degree_add_degree,
    coeff_eq_zero_of_natDegree_lt (show (9:K[X]).natDegree < f.natDegree + g.natDegree by
      rw [← map_ofNat C 9,natDegree_C]; omega)] at ht
  have he : (↑(3*f.natDegree+9:ℕ):K) = ↑(2*g.natDegree:ℕ) := by
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr (Good.ne_zero h.f0))
      (leadingCoeff_ne_zero.mpr (Good.ne_zero h.g0)))
    push_cast at ht ⊢
    linear_combination ht
  have := (CharP.natCast_eq_natCast K 17).mp he
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 2*g.natDegree < 17)] at this
  omega

theorem Small.separable (h : Small f g) : f.Separable := by
  have hn : (9:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 9) (by decide)
  rw [separable_def']
  refine ⟨C (9:K)⁻¹*(9*g-2*X*derivative g),C (9:K)⁻¹*(3*X*g),?_⟩
  have he := h.source
  rw [theta_eq] at he
  push_cast at he
  have ht : C (9:K)⁻¹*9 = 1 := by rw [← map_ofNat C 9,← map_mul,inv_mul_cancel₀ hn,map_one]
  linear_combination C (9:K)⁻¹*he+ht

theorem Quartic.ne (h : Quartic r) : r ≠ 0 := by
  rintro rfl
  unfold Quartic at h
  norm_num at h
  have hh := (CharP.cast_eq_zero_iff K 17 64).mp (by simpa using h)
  exact (by decide : ¬ 17 ∣ 64) hh

structure Test (f g p : K[X]) (r : K) : Prop extends Small f g where
  p0 : p.coeff 0 = 1
  dp : p.natDegree ≤ 3
  angle : Quartic r
  cube : f ∣ C (3*r)*p^3+g

theorem Frame.test (h : Frame f g r) :
    ∃ A B D : K[X], Test A B D r := by
  obtain ⟨E,v,he,hv,hd,ht⟩ := h.cube
  have h₁ := h.small
  have hu := reverse_dvd h.df h.dg he hd
  have h₀ : X ∣ E := by
    have hb : X ∣ C v*g-E^3 := h.first.trans hd
    have hg := dvd_mul_of_dvd_right ((dvd_pow_self X (by decide : 10 ≠ 0)).trans h.second) (C v)
    exact prime_X.dvd_of_dvd_pow ((dvd_sub_right hg).mp hb)
  have hE := reverse_bound he (m := 1) (by simpa using h₀) (by decide)
  have hn : v ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul,zero_sub,dvd_neg] at hu
    have hw := (h₁.separable.squarefree.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp hu
    have hh := eq_zero_of_dvd_of_natDegree_lt hw (lt_of_le_of_lt hE (by rw [h₁.degrees.1]; decide))
    have he' := congrArg (reflect 4) hh
    rw [reflect_reflect,reflect_zero] at he'
    exact (hv.resolve_left (not_not.mpr rfl)) he'
  have hb := h.full
  have h₃ : (3:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 3) (by decide)
  have h₄ : E.coeff 4 ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide),zero_add] at ht
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₃ hn) hb) h.angle.ne ht
  refine ⟨_,_,C (E.coeff 4)⁻¹*reflect 4 E,h₁,?_,(natDegree_C_mul_le ..).trans hE,h.angle,?_⟩
  · rw [coeff_C_mul,coeff_reflect,revAt_le (by decide),Nat.sub_zero,inv_mul_cancel₀ h₄]
  have hx : 3*r*((E.coeff 4)⁻¹)^3 = -(v*g.coeff 12)⁻¹ := by
    field_simp
    linear_combination ht
  have hh : (v*g.coeff 12)⁻¹*v = (g.coeff 12)⁻¹ := by field_simp
  rw [mul_pow,← mul_assoc,← map_pow,← map_mul,hx,map_neg,neg_mul,neg_add_eq_sub]
  convert dvd_mul_of_dvd_right hu (C (v*g.coeff 12)⁻¹) using 1
  rw [mul_sub,← mul_assoc,← map_mul,hh]

end J2.FivePairs
