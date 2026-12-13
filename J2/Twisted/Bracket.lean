module

public import J2.Twisted.Scale
public import J2.Residue.Regular

/-! # Twisted Jacobian with parameter h and the polynomial change of variables -/

@[expose] public section
noncomputable section
namespace J2.Twisted
open MvPolynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {e d n : ℕ} {h : Polynomial K}
  {a b A B D : K} {i j : ℤ}

def op (h : Polynomial K) (E : ℤ) (P : Plane K) : Plane K :=
  (E:Plane K)*along (Polynomial.derivative h)*P-along h*pderiv 0 P

def br (h : Polynomial K) (E F : ℤ) (P Q : Plane K) :=
  op h E P*pderiv 1 Q-pderiv 1 P*op h F Q

theorem bracket (h : Polynomial K) (E F : ℤ) (P Q : Plane K) :
    br h E F P Q = along (Polynomial.derivative h)*localJac E F P Q +
      along (Polynomial.X*Polynomial.derivative h-h)*jac P Q := by
  simp only [br,op,localJac,radial,jac,map_sub,map_mul,along_X]
  ring

theorem bound (h : Polynomial K) (E F : ℤ) (hp : Bound (axis 1) P i) (hq : Bound (axis 1) Q j) :
    Bound (axis 1) (br h E F P Q) (i+j-1) := by
  rw [bracket]
  exact (((along_bound _).mul (hp.localJac hq E F)).mono (by simp [axis])).add
    (((along_bound _).mul (hp.jac hq)).mono (by simp [axis]))

theorem sub (h : Polynomial K) (E F : ℤ) (P Q S : Plane K) :
    br h E F P (Q-S) = br h E F P Q-br h E F P S := by
  simp only [br,op,map_sub]
  ring

theorem move (h : Polynomial K) (E F : ℤ) (P Q : Plane K) (m : Polynomial K) :
    br h E F (subst (x K) (moveY m) P) (subst (x K) (moveY m) Q) =
      subst (x K) (moveY m) (br h E F P Q) := by
  have hy : pderiv 1 (moveY m) = 1 := by
    rw [moveY,map_sub,along_dy,sub_zero]; exact pderiv_X_self _
  rw [bracket,bracket,localJac_subst_y,jac_subst,jac_x,hy]
  simp [subst_along]

theorem log_pow (h : Polynomial K) (n : ℕ) :
    along h*pderiv 0 (along h^n) = n*along (Polynomial.derivative h)*along h^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pderiv_pow,along_dx,Nat.add_sub_cancel,pow_succ (along h) n]
    ring

theorem Scaled.dy (h₁ : Scaled P U e d h) :
    scaleY (h^2) (pderiv 1 U)*along (h^2) = along h^e*pderiv 1 P := by
  rw [← scaleY_dy,h₁.eqn,pderiv_mul,pderiv_pow,along_dy]
  ring

theorem Scaled.op_eq (h₁ : Scaled P U e d h) :
    scaleY (h^2) (op h e U) = along h*
      (scaleY (h^2) (pderiv 1 U)*(along (Polynomial.derivative (h^2))*y K) -
        along h^e*pderiv 0 P) := by
  have he := congrArg (pderiv 0) h₁.eqn
  rw [scaleY_dx,pderiv_mul] at he
  rw [op,map_sub,map_mul,map_mul,map_mul,map_intCast,scaleY_along,scaleY_along,h₁.eqn,
    Int.cast_natCast]
  linear_combination -along h*he - P*log_pow h e

theorem change (hp : Scaled P U 2 d h) (hq : Scaled Q V 3 d h) :
    scaleY (h^2) (br h 2 3 U V)*along (h^2) = -(along h^6*jac P Q) := by
  rw [br,map_sub,map_mul,map_mul,show (2:ℤ) = ↑(2:ℕ) from rfl,
    show (3:ℤ) = ↑(3:ℕ) from rfl,hp.op_eq,hq.op_eq,jac]
  linear_combination along h^4*pderiv 0 Q*hp.dy - along h^3*pderiv 0 P*hq.dy

def rhs (h m : Polynomial K) (A B D : K) : Plane K :=
  C A*moveY m^2 + along h^4*(C B*x K+C D)

theorem change_source (hh : h ≠ 0)
    (hp : Scaled (C a*subst (y K) (x K) P) U 2 d h)
    (hq : Scaled (C b*subst (y K) (x K) Q) V 3 d h)
    (hj : jac P Q = C A*x K^2+C B*y K+C D) :
    br h 2 3 U V = rhs h 0 (a*b*A) (a*b*B) (a*b*D) := by
  apply scaleY_injective (pow_ne_zero 2 hh)
  apply mul_right_cancel₀ (along_ne (pow_ne_zero 2 hh))
  have hc : jac (y K) (x K) = -1 := by rw [jac_swap,jac_x]; simp [y]
  rw [change hp hq,jac_C_mul_left,jac_C_mul_right,jac_subst,hc,hj,rhs,moveY]
  simp only [map_zero,sub_zero,map_add,map_mul,map_pow,scaleY_along,
    show scaleY (h^2) (x K) = x K from subst_x _ _,
    show scaleY (h^2) (y K) = along (h^2)*y K from subst_y _ _,
    subst_x,subst_y,show ∀ z, scaleY (h^2) (C z) = C z from fun _ => subst_C _ _ _,subst_C]
  ring

end J2.Twisted
