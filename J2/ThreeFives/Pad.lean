module

public import J2.ThreeFives.Triangle

/-! # Removing the pole in the final pair of coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial Residue Cover TwoRoots

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}
    {a c : K} {n m : ℕ}

def pole (n : ℕ) (W : Plane K) := reindex (mixed 1 0) n 0 W
def bend (d : K) := x K*(x K*y K-C d)
def pad (n : ℕ) (d : K) (W : Plane K) := subst (x K) (bend d) (pole n W)

def den (a c d : K) := 1+x K*(C c+C a*bend d)
def rest (a c d : K) := y K+(C c+C a*bend d)*(x K*y K-C d)
def time (a c d : K) := den a c d*rest a c d

theorem den_border (a c d : K) : border (den a c d) = 1 := by simp [den,border_x]

theorem den_ne (a c d : K) : embed K (den a c d) ≠ 0 :=
  (OnAxis.poly _).ne (by rw [den_border]; exact one_ne_zero)

theorem line_at (a c d : K) :
    atPair (base K) (embed K (bend d)) (X₀ K)⁻¹ (line a c) = embed K (den a c d)/X₀ K := by
  rw [line,map_add,map_add,map_mul,at_y,at_C,at_x,at_C,den,map_add,map_one,map_mul,map_add,map_mul]
  simp only [base,RingHom.comp_apply,X₀]
  have := sx_ne K
  field_simp
  ring

theorem time_at (a c d : K) :
    embed K (den a c d)/X₀ K*(embed K (den a c d)/X₀ K*embed K (bend d)+base K d) =
      embed K (time a c d) := by
  simp only [time,den,rest,bend,base,RingHom.comp_apply,X₀,map_mul,map_add,map_sub,map_one]
  have := sx_ne K
  field_simp
  ring

theorem pole_at {M : Type*} [Field M] (hp : Bound (axis 1) P n)
    (f : K →+* M) {A : M} (ha : A ≠ 0) (B : M) :
    atPair f A B (pole n P) = A^n*atPair f B A⁻¹ P := by
  rw [pole,P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hh := hp _ hl
  rw [wt_axis] at hh
  have he : A^((n:ℤ)-wt (mixed 1 0) l).toNat = A^n*(A⁻¹)^(l 1) := by
    rw [wt_mixed,one_mul,zero_mul,sub_zero,← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hh),zpow_sub₀ ha,zpow_natCast,zpow_natCast,inv_pow,div_eq_mul_inv]
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,he]
  ring

theorem pad_eval {M : Type*} [Field M] (hp : Bound (axis 1) P n)
    (f : K →+* M) {A : M} (ha : A ≠ 0) (B : M) (d : K) :
    atPair f A B (pad n d P) =
      A^n*atPair f (atPair f A B (bend d)) A⁻¹ P := by
  rw [pad,at_subst,at_x,pole_at hp f ha]

theorem to_old (h : Side P E L d) (a c : K) :
    atPair (base K) (embed K (bend d)) (X₀ K)⁻¹ (skew a c (chart E d P)) =
    atPair (base K) (embed K (time a c d)) (X₀ K/embed K (den a c d)) (old E P) := by
  rw [skew,at_subst,line_at,at_x,h.chart_at _ (div_ne_zero (den_ne a c d) (sx_ne _)),time_at,inv_div]

theorem pad_exists (h : Side P E L d) (a c : K) :
    ∃ T, pad E d (skew a c (chart E d P)) = x K^E*T := by
  have hp : Bound (axis 1) (skew a c (chart E d P)) E := by
    intro l hl
    have := skew_degree a c h.degree _ hl
    rw [wt_ordinary,degree_pair] at this
    rw [wt_axis]; omega
  have he : embed K (pad E d (skew a c (chart E d P))) =
      X₀ K^E*atPair (base K) (embed K (time a c d)) (X₀ K/embed K (den a c d)) (old E P) := by
    rw [pad,map_subst,pole_at hp _ (sx_ne _)]
    exact congrArg (fun q => X₀ K^E*q) (to_old h a c)
  have hu : OnAxis (embed K (den a c d)) (Polynomial.C 1) := by
    simpa only [map_one,den_border] using OnAxis.poly (den a c d)
  have hv := OnAxis.xzero.mul (hu.inv one_ne_zero)
  rw [← div_eq_mul_inv] at hv
  obtain ⟨p,hp'⟩ := (OnAxis.poly _).evaluate hv (old E P) (f := embed K (time a c d))
  obtain ⟨T,ht⟩ := hp'.integral he
  exact ⟨T,inj K (by rw [map_mul,map_pow,ht,he])⟩

theorem pad_at {M : Type*} [Field M] (hp : Bound (axis 1) P n)
    (he : pad n d P = x K^n*T) (f : K →+* M) {A : M} (ha : A ≠ 0) (B : M) :
    atPair f A B T = atPair f (A*(A*B-f d)) A⁻¹ P := by
  have hh := pad_eval hp f ha B d
  rw [he,map_mul,map_pow,at_x,bend,map_mul,map_sub,map_mul,at_x,at_y,at_C] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ ha) hh

end J2.ThreeFives
