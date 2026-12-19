module

public import J2.Octuple380.Model
public import J2.IntegralAxis.Degree

/-! # The angular equation and its first two variations -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open Polynomial IntegralAxis
variable {K : Type*} [Field K] {F G : Plane K} {a b c d u v w k t J : K}
    {A B D H I L V W M N f g T : K[X]} {i j n m : ℕ}

structure Equations (A D B I W H : K[X]) (J a b : K) : Prop where
  angle : br 3 5 A D = C J*X^2
  first : br 2 5 B D + br 3 4 A I = C (2*J*b)*X
  second : br 1 5 W D + br 2 4 B I + br 3 3 A H = C J*(C b^2+2*C a*X)

structure System (A D B I W H : K[X]) (J a b : K) : Prop extends Equations A D B I W H J a b where
  jn : J ≠ 0
  da : A.natDegree = 9
  db : B.natDegree = 7
  dw : W.natDegree ≤ 5
  a0 : A.coeff 0 = 0
  d0 : D.coeff 0 = 0
  d1 : D.coeff 1 = 0
  foot : B.coeff 0 = b*A.coeff 1
  square : 3*A.coeff 9*W.coeff 5 = B.coeff 7^2

theorem angular (h : Model F G a b J) :
    Equations (coeffX F 0) (coeffX G 0) (coeffX F 1) (coeffX G 1)
      (coeffX F 2) (coeffX G 2) J a b := by
  obtain ⟨S,hs⟩ := h.source
  have scale_coeff (a : K) (P : Plane K) (i : ℕ) :
      coeffX (MvPolynomial.C a*P) i = C a*coeffX P i := by
    ext j
    rw [coeffX_coeff,coeff_C_mul,coeffX_coeff,entry,entry,MvPolynomial.coeff_C_mul]
  have hh (i : ℕ) (hi : i < 3) : coeffX (localJac 3 5 F G) i =
      C J*coeffX (line a b^2) i := by
    rw [hs,coeffX_add,scale_coeff,show coeffX (x K^3*S) i = 0 by
      ext j
      rw [coeffX_coeff,entry_x_pow_mul hi,coeff_zero],add_zero]
  have he : line a b = x K^0*vertical X+x K^1*vertical (C b)+x K^2*vertical (C a) := by
    simp [line]; ring
  have h₀ := hh 0 (by decide)
  have h₁ := hh 1 (by decide)
  have h₂ := hh 2 (by decide)
  simp only [pow_two,localJac,coeffX_sub,coeffX_mul,coeffX_radial,coeffX_dy,
    Finset.sum_range_succ,Finset.sum_range_zero] at h₀ h₁ h₂
  simp only [he,coeffX_add,coeffX_x_vertical] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  constructor <;> norm_num [br,map_ofNat]
  · linear_combination h₀
  · linear_combination h₁
  · linear_combination h₂

theorem system (h : Model F G a b J) :
    System (coeffX F 0) (coeffX G 0) (coeffX F 1) (coeffX G 1)
      (coeffX F 2) (coeffX G 2) J a b := by
  have hw (i j : ℕ) (hi : 2*i+j=9) : (coeffX F i).natDegree ≤ j := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeffX_coeff]
    by_contra he
    have := h.high.weight _ (MvPolynomial.mem_support_iff.mpr he)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  refine ⟨angular h,h.jn,le_antisymm (hw _ _ rfl) ?_,le_antisymm (hw _ _ rfl) ?_,
    hw _ _ rfl,?_,?_,?_,?_,?_⟩
  · exact le_natDegree_of_ne_zero (by rw [coeffX_coeff]; exact h.high.top)
  · exact le_natDegree_of_ne_zero (by rw [coeffX_coeff]; exact h.high.middle)
  · rw [coeffX_coeff,h.f0]
  · rw [coeffX_coeff,h.g0]
  · rw [coeffX_coeff,h.g1]
  · rw [coeffX_coeff,coeffX_coeff,h.foot]
  rw [coeffX_coeff,coeffX_coeff,coeffX_coeff,h.high.square]

end J2.Octuple380
