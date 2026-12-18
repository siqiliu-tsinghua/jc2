module

public import J2.Split360.Operator

/-! # The ordinary clock on the three centres -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {b e u v a c : K} {F G S : K[X]}

theorem move_pair (b e : K) :
    (pair b).comp (X+C e) = quadratic (2*e-b) (e*(e-b)) := by
  rw [pair,quadratic,mul_comp,sub_comp,X_comp,C_comp,map_sub,map_mul,map_ofNat,map_mul,map_sub]
  ring

theorem move_op (j l m : K) (e b : K) (F : K[X]) :
    op j l m (2*e-b) (e*(e-b)) (F.comp (X+C e)) =
    (C j*(X-C e)*pair b*derivative F+
      (C l*pair b-C m*(X-C e)*derivative (pair b))*F).comp (X+C e) := by
  simp only [op,← move_pair,mul_comp,sub_comp,add_comp,X_comp,C_comp,
    derivative_comp,derivative_X_add_C,one_mul,add_sub_cancel_right]

theorem clock_op [CharZero K] (h : Clock 1 15 (shape b e^5) S 1)
    (hb : b ≠ 0) (he : e ≠ 0) (hd : e ≠ b) :
    ∃ T, op 3 2 4 (2*e-b) (e*(e-b)) T=1 := by
  have hh (z : K) (hz : (shape b e^5).IsRoot z) : 1 ≤ S.rootMultiplicity z :=
    (rootMultiplicity_pos h.nonzero).mpr (h.at_root hz).1
  have ht := three_dvd h.nonzero hb he hd.symm
    (hh 0 (by simp [shape,pair,IsRoot])) (hh b (by simp [shape,pair,IsRoot]))
    (hh e (by simp [shape,pair,IsRoot]))
  simp only [pow_one] at ht
  obtain ⟨T,hT⟩ := ht
  change S = pair b*(X-C e)*T at hT
  refine ⟨(C (-5)*T).comp (X+C e),?_⟩
  rw [move_op]
  suffices C (3:K)*(X-C e)*pair b*derivative (C (-5)*T)+
      (C (2:K)*pair b-C (4:K)*(X-C e)*derivative (pair b))*(C (-5)*T)=1 by
    rw [this,one_comp]
  apply mul_left_cancel₀ h.nz
  have hc := h.eqn
  rw [hT,shape,derivative_pow,derivative_mul,derivative_X_sub_C,derivative_pow,
    derivative_mul,derivative_mul,derivative_X_sub_C] at hc
  rw [derivative_C_mul,shape]
  norm_num at hc ⊢
  simp only [map_ofNat] at hc ⊢
  linear_combination hc

end J2.Split360
