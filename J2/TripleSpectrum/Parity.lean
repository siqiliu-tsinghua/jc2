module

public import J2.TripleSpectrum.Point

/-! # Reflection symmetry of the normalized cubic root -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}
    {f : ℕ → K}

theorem Regular.reflection (h : Regular A B U V z J) :
    subst (x K) (-(y K)) U = U := by
  have hf : subst (x K) (-(y K)) (vertical (cubic z)) = -vertical (cubic z) := by
    simp only [cubic,map_mul,map_sub,map_pow,vertical_X,vertical_C,subst_C,subst_y]
    ring
  have ho := h.odd (-1) (by norm_num)
  norm_num [dilate] at ho
  have he := congrArg (Exchange.scale 1 (cubic z)) ho
  rw [map_neg,h.left.eqn] at he
  have ht := congrArg (subst (x K) (-(y K))) h.left.eqn
  rw [map_mul,map_pow,hf] at ht
  simp only [Exchange.scale,subst_subst,subst_x,subst_y,pow_one,map_mul,map_neg,hf,mul_neg] at ht he
  have hn : vertical (cubic z) ≠ 0 := fun hh => h.left.ne (by
    simpa using congrArg border hh)
  apply mul_left_cancel₀ (pow_ne_zero 3 hn)
  linear_combination ht+he

theorem Regular.reflected (h : Regular A B U V z J) (t : K) :
    point t U = point (-t) U := by
  have hm : (point t).comp (subst (x K) (-(y K))) = point (-t) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change point t (subst (x K) (-(y K)) (x K)) = point (-t) (x K)
      simp
    change point t (subst (x K) (-(y K)) (y K)) = point (-t) (y K)
    simp
  rw [← hm,AlgHom.comp_apply,h.reflection]

theorem Regular.even [CharZero K] (h : Regular A B U V z J) (g : Expansion U V H F T f)
    (hi : i < 10) : (coeffX H i).eval z = (coeffX H i).eval (-z) := by
  have ha := point_agree g.cube z
  have hb := point_agree g.cube (-z)
  rw [h.reflected z,map_pow] at ha
  rw [map_pow] at hb
  rw [← point_coeff,← point_coeff]
  exact (cube_match (point_zero g.unit z) (point_zero g.unit (-z)) (ha.symm.trans hb)).coeff hi

end J2.TripleSpectrum
