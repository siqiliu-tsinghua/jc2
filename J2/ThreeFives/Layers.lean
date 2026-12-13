module

public import J2.ThreeFives.Rows
public import J2.TwoTwenty.Cramer

/-! # Normalizing the two angular polynomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial

theorem grad_scale (e : ℕ) (a : K) (f : Polynomial K) :
    grad e (C a*f) = C a*grad e f := by
  rw [grad,grad,TwoTwenty.D_const]
  ring

theorem Axis.scale (ha : Axis e L b d f F H) (a : K) :
    Axis e L b d (C a*f) (C a*F) (C a*H) := by
  constructor
  · convert dvd_mul_of_dvd_right ha.mean (C a) using 1
    simp only [firstRow,grad_scale]; ring
  convert dvd_mul_of_dvd_right ha.variance (C a^2) using 1
  simp only [firstRow,secondRow,grad_scale]; ring

theorem pair_scale (r s i j : ℕ) (a b : K) (f g : Polynomial K) :
    pair r s i j (C a*f) (C b*g) = C (a*b)*pair r s i j f g := by
  simp only [pair,TwoTwenty.D_const,map_mul]
  ring

theorem Rows.scale (h : Rows r s J u f g F G H I) (a b : K) :
    Rows r s (a*b*J) u (C a*f) (C b*g) (C a*F) (C b*G) (C a*H) (C b*I) := by
  constructor
  · rw [← pair_self,pair_scale,pair_self,h.pure,map_mul _ (a*b),mul_assoc]
  · rw [linear,pair_scale,pair_scale,← mul_add,← linear,h.first,mul_zero]
  rw [linear,pair_scale,pair_scale,pair_scale,← mul_add,← linear,← mul_add,h.second,
    map_mul _ (a*b)]
  ring

structure Pure (r s : ℕ) (J : K) (f g : Polynomial K) : Prop where
  left : 1 < r
  right : r < s
  total : r+s = 7
  jn : J ≠ 0
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  df : 2*f.natDegree ≤ 5*r
  dg : 2*g.natDegree ≤ 5*s
  equation : GD.theta s r f g = C J*X^17

structure Layers (r s : ℕ) (J u L b d : K) (f g F G H I : Polynomial K) : Prop where
  pure : Pure r s J f g
  rows : Rows r s J u f g F G H I
  ln : L ≠ 0
  axis : Axis r L b d f F H
  dF : 2*F.natDegree ≤ 5*r+1
  dG : 2*G.natDegree ≤ 5*s+1
  dH : 2*H.natDegree ≤ 5*r+2
  dI : 2*I.natDegree ≤ 5*s+2

theorem Model.layers {P Q : Plane K} (h : Model P Q r s a c L d J)
    (hr : 1 < r) (hs : r < s) (hrs : r+s = 7) :
    ∃ K₀ v : K, ∃ f g F G H I : Polynomial K, Layers r s K₀ v L (secondTerm L d c) d f g F G H I := by
  let A := (revLayer P r 0).coeff 0
  let B := (revLayer Q s 0).coeff 0
  have ha : A ≠ 0 := h.left.nonzero
  have hb : B ≠ 0 := h.right.nonzero
  have ht := (h.rows hrs).scale A⁻¹ B⁻¹
  have h₁ (i : ℕ) : 2*(C A⁻¹*revLayer P r i).natDegree ≤ 5*r+i :=
    (Nat.mul_le_mul_left _ (natDegree_C_mul_le ..)).trans (h.left.bound i)
  have h₂ (i : ℕ) : 2*(C B⁻¹*revLayer Q s i).natDegree ≤ 5*s+i :=
    (Nat.mul_le_mul_left _ (natDegree_C_mul_le ..)).trans (h.right.bound i)
  refine ⟨_,_,_,_,_,_,_,_,⟨hr,hs,hrs,?_,?_,?_,h₁ 0,h₂ 0,ht.pure⟩,ht,h.ln,
    (h.first.axis h.left h.ln hr).scale A⁻¹,h₁ 1,h₂ 1,h₁ 2,h₂ 2⟩
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero ha) (inv_ne_zero hb))
      (mul_ne_zero h.jn (pow_ne_zero _ h.an))
  · rw [coeff_C_mul]; exact inv_mul_cancel₀ ha
  rw [coeff_C_mul]; exact inv_mul_cancel₀ hb

theorem Pure.types (p : Pure r s J f g) : r = 3 ∧ s = 4 ∨ r = 2 ∧ s = 5 := by
  have := p.left
  have := p.right
  have := p.total
  omega

theorem Pure.degrees (p : Pure r s J f g) :
    f.natDegree + g.natDegree = 17 ∧
    (r = 3 ∧ s = 4 ∧ f.natDegree = 7 ∧ g.natDegree = 10 ∨
     r = 2 ∧ s = 5 ∧ f.natDegree = 5 ∧ g.natDegree = 12) := by
  have h := GD.theta_le s r f g
  rw [p.equation,natDegree_C_mul p.jn,natDegree_X_pow] at h
  have := p.df
  have := p.dg
  have := p.types
  omega

end J2.ThreeFives
