module

public import J2.TwoRoots.Support
public import J2.Local.Unpad

/-! # Regularity at w = 0 and the new source for the bracket -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

variable {K : Type*} [Field K] {U V R S : Plane K} {e i : ℕ} {J : K}

theorem gap (U : Plane K) (hi : i < e) :
    entry (reindex (mixed 3 1) e 1 U) i 0 = 0 := by
  by_contra hn
  obtain ⟨m,_,hm⟩ := reindex_hit (mem_support_iff.mpr hn)
  rw [idx_eq_iff,wt_mixed] at hm
  omega

namespace Coords
variable (s : Coords K)

theorem last0 : border s.last = Polynomial.X := by simp [last]

theorem constant (U : Plane K) (he : 0 < e) : (border (s.finish e U)).coeff 0 = 0 := by
  rw [finish,border_subst,s.last0,Polynomial.comp_X,border_coeff]
  exact gap _ he

theorem linear (U : Plane K) :
    (coeffX (s.finish 2 U) 1).coeff 0 = s.u*(border (s.finish 2 U)).coeff 1 := by
  have h : border (pderiv 0 s.last) = Polynomial.C s.u := by simp [last]
  rw [← border_dx,finish,pderiv_subst,map_add,map_mul,map_mul,border_subst,border_subst,
    border_subst,s.last0,Polynomial.comp_X,Polynomial.comp_X,Polynomial.comp_X,h,
    border_dy,border_dx,show pderiv 0 (x K) = 1 from pderiv_X_self _,map_one,mul_one,
    Polynomial.coeff_add,Polynomial.coeff_mul_C,
    coeffX_coeff,gap _ (by decide : 1 < 2),Polynomial.coeff_derivative]
  simp [mul_comm]

theorem tilt_jac (hj : jac R S = C J*x K^1) :
    jac (s.tilt R) (s.tilt S) = C J*s.first := by
  have he : jac s.first s.second = 1 := by
    simp [jac,first,second,x,y]
    linear_combination s.unit_C
  rw [tilt,jac_subst,he,hj,pow_one,map_mul,subst_x,subst_C,mul_one]

theorem finish_jac (hp : Bound (mixed 3 1) U 2) (hq : Bound (mixed 3 1) V 3)
    (hj : jac U V = C J*s.first) :
    localJac 2 3 (s.finish 2 U) (s.finish 3 V) = target s.u s.L s.a s.c (-J*s.t) := by
  have he : localJac 0 0 U V = -x K*jac U V := by
    simp only [localJac,radial,Int.cast_zero,jac]; ring
  rw [hj,first] at he
  have h : mixed 3 1 = inward (-3) 1 := by
    funext i
    fin_cases i <;> norm_num
  have hx : localJac 0 0 U V =
      C (-J)*(x K^2*y K^0) + C (-J*s.t)*(x K^1*y K^1) + C (-J*s.c)*(x K^1*y K^0) := by
    rw [he]; simp; ring
  rw [h] at hp hq
  have hh := reindex_inward hp hq 0 0
  rw [mul_zero,zero_add,zero_add,Int.cast_one,one_mul,hx,map_add,map_add,
    reindex_xy,reindex_xy,reindex_xy] at hh
  rw [finish,finish,localJac_subst_y,h,target_eq]
  norm_num at hh ⊢
  rw [hh]
  have ht : pderiv 1 s.last = 1 := by simp [last,x,y]
  rw [ht,mul_one]
  simp only [map_add,map_mul,map_pow,subst_C,subst_x,subst_y,last,map_neg]
  linear_combination (C J*x K^4+C J*C s.c*x K^3)*s.unit_C

end Coords
end J2.TwoRoots
