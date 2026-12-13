module

public import J2.NinetyNine.EightScale
public import J2.Residue.Regular

/-!
# The bracket associated with the two scaling factors

The logarithmic derivative of s is M/D. Multiplication by D makes
the bracket polynomial even along the zeros of the light factor.
-/

@[expose] public section
noncomputable section
namespace J2.NinetyNine.Eight
open MvPolynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {α : Family K} {J : K} {n : ℕ}
  {E F : ℤ} {a b : ℤ}

open Polynomial in
def M (α : Family K) : Polynomial K := α.poly+5*Polynomial.X*derivative α.poly

open Polynomial in
def N (α : Family K) : Polynomial K := 5*Polynomial.X*derivative α.poly

open Polynomial in
def D (α : Family K) : Polynomial K := Polynomial.X*α.poly

def twist (α : Family K) (E : ℤ) (P : Plane K) : Plane K :=
  (E:Plane K)*along (M α)*P-along (D α)*pderiv 0 P

def br (α : Family K) (E F : ℤ) (P Q : Plane K) : Plane K :=
  twist α E P*pderiv 1 Q-pderiv 1 P*twist α F Q

theorem br_eq (α : Family K) (E F : ℤ) (P Q : Plane K) :
    br α E F P Q = along (M α)*localJac E F P Q - along (N α)*localJac 0 0 P Q := by
  simp only [br,twist,M,D,N,localJac,radial,map_mul,map_add,along_X,map_ofNat,Int.cast_zero]
  ring

theorem br_bound (α : Family K) (E F : ℤ) (hp : Bound (axis 1) P a) (hq : Bound (axis 1) Q b) :
    Bound (axis 1) (br α E F P Q) (a+b-1) := by
  rw [br_eq]
  have h₁ := (along_bound (M α)).mul (hp.localJac hq E F)
  have h₂ := (along_bound (N α)).mul (hp.localJac hq 0 0)
  exact (h₁.mono (by simp [axis])).sub (h₂.mono (by simp [axis]))

theorem br_sub (α : Family K) (E F : ℤ) (P Q U : Plane K) :
    br α E F P (Q-U) = br α E F P Q - br α E F P U := by
  rw [br_eq,br_eq,br_eq,localJac_sub,localJac_sub]
  ring

theorem br_move (α : Family K) (E F : ℤ) (P Q : Plane K) (G : Polynomial K) :
    br α E F (subst (x K) (moveY G) P) (subst (x K) (moveY G) Q) =
      subst (x K) (moveY G) (br α E F P Q) := by
  have hy : pderiv 1 (moveY G) = 1 := by
    rw [moveY,map_sub,along_dy,sub_zero]; exact pderiv_X_self _
  rw [br_eq,br_eq,localJac_subst_y,localJac_subst_y,hy]
  simp [subst_along]

theorem s_log (α : Family K) : D α*Polynomial.derivative (s α) = M α*s α := by
  simp only [D,s,M,Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.derivative_X]
  norm_num [map_ofNat]
  ring

theorem log_pow (α : Family K) (n : ℕ) :
    along (D α)*pderiv 0 (along (s α)^n) = n*along (M α)*along (s α)^n := by
  have he := congrArg (along (K := K)) (s_log α)
  rw [map_mul,map_mul,← along_dx] at he
  cases n with
  | zero => simp
  | succ n =>
    rw [pderiv_pow,Nat.add_sub_cancel,pow_succ (along (s α)) n]
    linear_combination (↑(n+1:ℕ):Plane K)*along (s α)^n*he

theorem Scaled.dy (h : Scaled U P n α) :
    scaleY (r α) (pderiv 1 P)*along (r α) = along (s α)^n*pderiv 1 U := by
  rw [← scaleY_dy,h.eqn,pderiv_mul,pderiv_pow,along_dy]
  ring

theorem Scaled.twist_eq (h : Scaled U P n α) :
    scaleY (r α) (twist α n P) = along (D α)*
      (scaleY (r α) (pderiv 1 P)*(along (Polynomial.derivative (r α))*y K) -
        along (s α)^n*pderiv 0 U) := by
  have he := congrArg (pderiv 0) h.eqn
  rw [scaleY_dx,pderiv_mul] at he
  rw [twist,map_sub,map_mul,map_mul,map_mul,map_intCast,scaleY_along,scaleY_along,h.eqn,Int.cast_natCast]
  linear_combination -along (D α)*he - U*log_pow α n

theorem br_change (hp : Scaled U P 2 α) (hq : Scaled V Q 3 α) :
    scaleY (r α) (br α 2 3 P Q)*along (r α) =
      -(along (D α)*along (s α)^5*jac U V) := by
  rw [br,map_sub,map_mul,map_mul,show (2:ℤ) = ↑(2:ℕ) from rfl,
    show (3:ℤ) = ↑(3:ℕ) from rfl,hp.twist_eq,hq.twist_eq,jac]
  linear_combination along (D α)*along (s α)^3*pderiv 0 V*hp.dy
    - along (D α)*along (s α)^2*pderiv 0 U*hq.dy

theorem br_scaled (hp : Scaled U P 2 α) (hq : Scaled V Q 3 α)
    (hj : jac U V = -(C J*y K)) :
    br α 2 3 P Q = C J*(along (α.poly^22)*y K) := by
  apply scaleY_injective (rn α)
  apply mul_right_cancel₀ (along_ne (rn α))
  have he : D α * s α^5 = α.poly^22*r α^2 := by
    rw [D,s,r,mul_pow,mul_pow]
    ring
  rw [br_change hp hq,hj,← map_pow,← map_mul,he,map_mul,map_pow along (r α),
    map_mul (scaleY _),map_mul (scaleY _),scaleY_along,scaleY,subst_C,subst_y]
  ring

end J2.NinetyNine.Eight
