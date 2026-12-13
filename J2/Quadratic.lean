module

public import J2.Eigen
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Classification of the ordinary quadratic auxiliary polynomial -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P L : Plane K}

theorem quadratic_shape (h : IsWeightedHomogeneous ordinary L 2) :
    ∃ a b c : K, L = C b * (x K * y K) + C a * x K ^ 2 + C c * y K ^ 2 := by
  let f := fun i j => L.coeff (idx i j)
  have e : L = monomial (idx 1 1) (f 1 1) + monomial (idx 2 0) (f 2 0) +
      monomial (idx 0 2) (f 0 2) := by
    ext m
    have h₀ : idx 1 1 ≠ idx 2 0 := fun h => by simpa using congrArg (· 1) h
    have h₁ : idx 1 1 ≠ idx 0 2 := fun h => by simpa using congrArg (· 0) h
    have h₂ : idx 2 0 ≠ idx 0 2 := fun h => by simpa using congrArg (· 0) h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
    by_cases he : idx 1 1 = m
    · subst m; simp [f,Ne.symm h₀,Ne.symm h₁]
    by_cases hi : idx 2 0 = m
    · subst m; simp [f,h₀,Ne.symm h₂]
    by_cases hj : idx 0 2 = m
    · subst m; simp [f,h₁,h₂]
    simp only [ite_eq_right he,ite_eq_right hi,ite_eq_right hj,add_zero]
    by_contra hm
    have hdeg := wt_eq_of_mem h (mem_support_iff.mpr hm)
    rw [wt_ordinary,degree_pair] at hdeg
    have hh : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 := by omega
    rcases hh with h0|h0|h0
    · exact hj (exp_ext (by simp [h0]) (by rw [idx_right]; omega))
    · exact he (exp_ext (by simp [h0]) (by rw [idx_right]; omega))
    · exact hi (exp_ext (by simp [h0]) (by rw [idx_right]; omega))
  exact ⟨f 2 0, f 1 1, f 0 2, by simpa [monomial_pair] using e⟩

theorem shear_quadratic (a b c z : K) (he : a - b*z + c*z^2 = 0) :
    subst (x K) (y K - C z * x K)
      (C b * (x K * y K) + C a * x K^2 + C c * y K^2) =
    C (b - 2*c*z) * (x K * y K) + C c * y K^2 := by
  simp only [map_add,map_mul,map_pow,subst_C,subst_x,subst_y]
  calc
    _ = C (b - 2*c*z) * (x K * y K) + C c * y K^2 +
        C (a - b*z + c*z^2) * x K^2 := by
      simp only [map_sub,map_add,map_mul,map_pow,map_ofNat]
      ring
    _ = _ := by rw [he,map_zero,zero_mul,add_zero]

variable [CharZero K] [IsAlgClosed K]

theorem quadratic_root (a b : K) {c : K} (hc : c ≠ 0) :
    ∃ z : K, a - b*z + c*z^2 = 0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*a*c) (by decide : 0 < 2)
  refine ⟨(b+t)/(2*c), ?_⟩
  field_simp
  grind

theorem quadratic_diagonal (h : IsWeightedHomogeneous ordinary L 2) (he : Eigen L) :
    ∃ (U V : Plane K) (d : K), LinearChange U V ∧ subst U V L = C d * (x K * y K) := by
  obtain ⟨a,b,c,hl⟩ := quadratic_shape h
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_mul, add_zero] at hl
    rw [hl] at he ⊢
    have hb := eigen_xy_xpow 1 he
    exact ⟨_,_,b,linear_shear (a/b),by simpa using shear_xy_xpow a 1 hb⟩
  obtain ⟨z,hz⟩ := quadratic_root a b hc
  have e := shear_quadratic a b c z hz
  rw [← hl] at e
  have h' := he.subst (linear_shear z).det (linear_shear z).auto
  rw [e] at h'
  have hd := eigen_xy_y2 h'
  refine ⟨_,_,b-2*c*z,(linear_shear_x (c/(b-2*c*z))).comp (linear_shear z), ?_⟩
  rw [← subst_subst, e]
  exact shear_xy_y2 c hd

theorem ordinary_monomial {g : ℕ} (h : HasAux ordinary P) (hp : P ≠ 0)
    (hw : IsWeightedHomogeneous ordinary P g) :
    ∃ (U V : Plane K) (i j : ℕ), LinearChange U V ∧
      MonoAt (subst U V P) i j ∧ i+j = g ∧ i ≠ j := by
  obtain ⟨L,hl,hj⟩ := h
  obtain ⟨U,V,d,hc,hd⟩ := quadratic_diagonal hl ⟨P,hp,hj⟩
  have he := jac_subst U V P L
  rw [hd,hj,hc.det,mul_one] at he
  have hn := (map_ne_zero_iff (subst U V) hc.auto.1).mpr hp
  have h' := homogeneous_subst hw hc.left hc.right
  obtain ⟨i,j,hm,hij⟩ := monoAt_of_xy hn h' (by simp [ordinary]) he
  have hg := wt_eq_of_mem h' hm.mem
  rw [wt_ordinary,degree_pair,idx_left,idx_right] at hg
  exact ⟨U,V,i,j,hc,hm,by omega,hij⟩

end J2
