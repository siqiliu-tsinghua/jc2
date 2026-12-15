module

public import J2.CubicOrbit.Balance

/-! # A normalized balance cannot escape at infinity in characteristic sixty-one -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

variable {K : Type*} [Field K] {A H G L F : K[X]} {a b c d z : K} {i j n : ℕ}

open Good

variable [CharP K 61]

private theorem scalar {l u v w : K} (e1 : 3*b-2*u = 0)
    (e2 : 6*c+b*u-4*v = 0) (e3 : 4*c*u-b*v-6*w = 0)
    (f1 : 14*b+18*l = 17*u) (f2 : 11*c+15*b*l = 17*v) (f3 : 12*c*l = 17*w) :
    c = 0 := by
  have h1 : u = 32*b := by grind
  have h2 : l = 43*b := by grind
  have h3 : c = 33*b^2 := by grind
  have h4 : v = 27*b^2 := by grind
  have h5 : b^3 = 0 := by grind
  rw [eq_zero_of_pow_eq_zero h5] at h3
  simpa using h3

theorem small_top (h : Balance 1 H G L) : (H.natDegree = 0 ∧ G.natDegree = 0 ∧ L.natDegree = 0) ∨
    (H.natDegree = 2 ∧ G.natDegree = 3 ∧ L.natDegree ≤ 1) := by
  have hd := h.dh
  have hg := h.dg
  have hl := h.dl
  have hn {p : K[X]} (hp : p.coeff 0 = 1) : p.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro he; simp [he] at hp)
  have he := h.first
  rw [one_pow,one_mul] at he
  have hu := h.second
  rw [one_pow,one_mul,one_pow,one_mul] at hu
  have ht := X_pow_dvd_iff.mp he (H.natDegree+G.natDegree) (by omega)
  rw [theta_top,mul_eq_zero_iff_right (hn h.g0),mul_eq_zero_iff_right (hn h.h0),
    sub_eq_zero,← Nat.cast_mul,← Nat.cast_mul] at ht
  have hb : 3*H.natDegree = 2*G.natDegree := by
    by_contra he
    rcases lt_or_gt_of_ne he with he|he
    · apply natCast_nonzero (K := K) (p := 61)
        (show 0 < 2*G.natDegree-3*H.natDegree by omega) (by omega)
      rw [Nat.cast_sub he.le,ht,sub_self]
    apply natCast_nonzero (K := K) (p := 61)
        (show 0 < 3*H.natDegree-2*G.natDegree by omega) (by omega)
    rw [Nat.cast_sub he.le,ht,sub_self]
  have hh : H.natDegree+L.natDegree ≤ G.natDegree := by
    by_contra! ht'
    have hv := congrArg (fun f : K[X] => f.coeff (H.natDegree+L.natDegree)) hu
    rw [coeff_sub,coeff_ofNat_mul,theta_top,coeff_mul_degree_add_degree,
      coeff_ofNat_mul,coeff_eq_zero_of_natDegree_lt ht'] at hv
    have hn' := natCast_nonzero (K := K) (p := 61)
      (show 0 < 17+L.natDegree-3*H.natDegree by omega) (by omega)
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul] at hn'
    apply mul_ne_zero (mul_ne_zero hn' (hn h.h0)) (hn h.l0)
    push_cast at hv ⊢
    linear_combination hv
  omega

theorem constant (h : Balance 1 H G L) : H = 1 ∧ G = 1 ∧ L = 1 := by
  rcases small_top h with ⟨hh,hg,hl⟩|⟨hh,hg,hl⟩
  · rw [eq_C_of_natDegree_eq_zero hh,eq_C_of_natDegree_eq_zero hg,eq_C_of_natDegree_eq_zero hl,
      h.h0,h.g0,h.l0,map_one]
    exact ⟨rfl,rfl,rfl⟩
  have he := h.first
  rw [one_pow,one_mul] at he
  have hu := h.second
  rw [one_pow,one_mul,one_pow,one_mul] at hu
  have e₁ := X_pow_dvd_iff.mp he 1 (by decide)
  have e₂ := X_pow_dvd_iff.mp he 2 (by decide)
  have e₃ := X_pow_dvd_iff.mp he 3 (by decide)
  have f₁ := congrArg (fun f : K[X] => f.coeff 1) hu
  have f₂ := congrArg (fun f : K[X] => f.coeff 2) hu
  have f₃ := congrArg (fun f : K[X] => f.coeff 3) hu
  have h₃ : H.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have l₂ : L.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have l₃ : L.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [theta_sum,coeff_product,coeff_ofNat_mul,Finset.sum_range_succ,h.h0,h.g0,h.l0,
    h₃,l₂,l₃] at e₁ e₂ e₃ f₁ f₂ f₃
  have hc : H.coeff 2 = 0 := by
    apply scalar (b := H.coeff 1) (l := L.coeff 1) (u := G.coeff 1)
      (v := G.coeff 2) (w := G.coeff 3)
    · linear_combination e₁
    · linear_combination e₂
    · linear_combination e₃
    · linear_combination f₁
    · linear_combination f₂
    · linear_combination f₃
  rw [← hh,coeff_natDegree,leadingCoeff_eq_zero] at hc
  simp [hc] at hh

end J2.CubicOrbit
