module

public import J2.TriplePair392.Lift

/-! # The bracket after clearing both powers of the quadratic -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted

def op (P Q : Plane K) :=
  2*y K*(14*pderiv 0 P*Q - 10*P*pderiv 0 Q) - vertical (quad K)*jac P Q

def source (f : Polynomial K) (a b c : K) :=
  vertical (quad K)^22*(C a*(x K - vertical f)^2 + vertical (quad K)^2*(C b*y K+C c))

theorem coord_jac (f : Polynomial K) : jac (coord f) (y K) = vertical (quad K) := by
  rw [coord,jac_y,map_add,vertical_dx,Derivation.leibniz,vertical_dx]
  simp [x]

private theorem dx (hp : Bound (axis 0) P ↑(n+1:ℕ)) (f : Polynomial K) :
    subst (coord f) (y K) (pderiv 0 (raise (n+1) f P)) = vertical (quad K)^n*pderiv 0 P := by
  apply mul_right_cancel₀ (quad_ne K)
  have he := jac_subst_left (coord f) (y K) (raise (n+1) f P)
  rw [coord_jac,raise_subst f hp,jac_mul_left,jac_pow_left,jac_y (vertical _),
    vertical_dx,jac_y] at he
  rw [← he,pow_succ]
  ring

private theorem jac_power (P Q : Plane K) :
    jac (vertical (quad K)^10*P) (vertical (quad K)^14*Q) =
      vertical (quad K)^24*jac P Q + 2*y K*vertical (quad K)^23*
        (14*pderiv 0 P*Q - 10*P*pderiv 0 Q) := by
  have hx := vertical_dx (quad K)
  have hy : pderiv 1 (vertical (quad K)) = 2*y K := by
    norm_num [quad,y]
  simp only [jac,Derivation.leibniz,pderiv_pow,hx,hy]
  norm_num
  ring

theorem op_raise (hp : Bound (axis 0) P 10) (hq : Bound (axis 0) Q 14)
    (he : jac P Q = C a*x K^2 + C b*y K + C c) (f : Polynomial K) :
    op (raise 10 f P) (raise 14 f Q) = source f (-a) (-b) (-c) := by
  apply coord_inj f
  have h := jac_subst (coord f) (y K) (raise 10 f P) (raise 14 f Q)
  rw [coord_jac,raise_subst f hp,raise_subst f hq,jac_power,he] at h
  simp only [op,source,map_add,map_mul,map_pow,map_sub,map_neg,map_ofNat,subst_x,subst_y,
    subst_vertical,subst_C]
  rw [show vertical (Polynomial.X : Polynomial K)^2 - vertical 1 = vertical (quad K) by
    rw [quad,map_sub,map_pow],mul_comm (vertical (quad K)) (subst _ _ (jac _ _)),← h,dx (n := 9) hp f,
    dx (n := 13) hq f,raise_subst f hp,raise_subst f hq,coord]
  ring

theorem op_scale (he : op P Q = source f a b c) (u v : K) :
    op (C u*P) (C v*Q) = source f (u*v*a) (u*v*b) (u*v*c) := by
  unfold op source at *
  simp only [jac_C_mul_left,jac_C_mul_right,Derivation.leibniz,pderiv_C,map_mul]
  linear_combination C u*C v*he

theorem quadratic [CharZero K] (h : Sixfold392.Input 5 P Q a c d J)
    (t w r : K) (hr : r ≠ 0) :
    ∃ A B D : K, A ≠ 0 ∧ B ≠ 0 ∧
      jac (dilate 1 r 1 (out a t w 5 P)) (dilate 1 r 1 (out a t w 7 Q)) =
        C A*x K^2 + C B*y K + C D := by
  let κ := -J/(2:ℕ)
  have hn : κ ≠ 0 := div_ne_zero (neg_ne_zero.mpr h.jn) (by norm_num)
  refine ⟨κ*r*(a^2)⁻¹,κ*r*r,κ*r*β a w,
    mul_ne_zero (mul_ne_zero hn hr) (inv_ne_zero (pow_ne_zero 2 h.an)),
    mul_ne_zero (mul_ne_zero hn hr) hr,?_⟩
  have hc : jac (x K) (C r*y K) = C r := by simp [jac,x,y]
  simp only [dilate,map_one,one_mul,jac_subst,hc,h.eq,offset,map_add,map_mul,map_pow,
    subst_C,subst_x,subst_y,κ]
  ring

end J2.TriplePair392
