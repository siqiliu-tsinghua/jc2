module

public import J2.ThreeEightyFour.QuinticMap

/-! # Transport of the radial bracket to the finite chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f : Polynomial K} {i j n b m q : ℕ}

open MvPolynomial
omit [CharZero K] [IsAlgClosed K]
variable {l r s : ℕ}

def dx (P : Plane K) := x K*pderiv 0 P
def dy (P : Plane K) := y K*pderiv 1 P

theorem scaled (m : ℕ) (a : ℕ) (P : Plane K) :
    view m ((a : Plane K)*P) = (a : Plane K)*view m P := by
  rw [← map_natCast (MvPolynomial.C : K →+* Plane K),C_mul',map_smul,C_mul']

theorem xder (hp : Fits P m) :
    view m (dx P) = 3*dy (view m P)-dx (view m P) := by
  rw [P.as_sum]
  simp only [dx,dy,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have h := inside hp hd
  rw [x,y,X_mul_pderiv_monomial,nsmul_eq_mul,scaled,mon,X_mul_pderiv_monomial,
    X_mul_pderiv_monomial,nsmul_eq_mul,nsmul_eq_mul,loc,idx_left,idx_right,
    Nat.cast_sub (show m ≤ d 0+d 1 by omega),Nat.cast_sub h]
  push_cast
  ring

theorem yder (hp : Fits P m) :
    view m (dy P) = m*view m P+dx (view m P)-2*dy (view m P) := by
  rw [P.as_sum]
  simp only [dx,dy,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have h := inside hp hd
  rw [x,y,X_mul_pderiv_monomial,nsmul_eq_mul,scaled,mon,X_mul_pderiv_monomial,
    X_mul_pderiv_monomial,nsmul_eq_mul,nsmul_eq_mul,loc,idx_left,idx_right,
    Nat.cast_sub (show m ≤ d 0+d 1 by omega),Nat.cast_sub h]
  push_cast
  ring

theorem rad (hp : Fits P m) (r : ℕ) :
    view m (radial r P) = r*view m P-(3*dy (view m P)-dx (view m P)) := by
  rw [radial,Int.cast_natCast,map_sub,scaled,← dx,xder hp]

theorem deriv_bound (hp : Fits P m) : Fits (dy P) m :=
  ((bound_y _ _).mul (hp.partial 1)).mono (by omega)

/-- Bracket in the finite chart. The y exponent counts total degree above
the lower vertex, and the x exponent counts the distance from the edge. -/
def bracket (r s : ℕ) (P Q : Plane K) :=
  (dy P-3*r*P)*radial s Q-radial r P*(dy Q-3*s*Q)

theorem transform (hp : Fits P (5*r)) (hq : Fits Q (5*s)) :
    view (5*r+5*s) (y K*localJac (8*r) (8*s) P Q) =
      bracket r s (view (5*r) P) (view (5*s) Q) := by
  have he : y K*localJac (8*r) (8*s) P Q =
      radial (↑(8*r:ℕ)) P*dy Q-dy P*radial (↑(8*s:ℕ)) Q := by
    unfold localJac dy
    push_cast
    ring
  rw [he,map_sub,mul (hp.radial _) (deriv_bound hq),mul (deriv_bound hp) (hq.radial _),
    rad hp,rad hq,yder hp,yder hq,bracket,radial,radial,← dx,← dx]
  push_cast
  ring

theorem Parent.bracket_eq (h : Parent P Q f J) :
    bracket 5 6 (view 25 P) (view 30 Q) = MvPolynomial.C J*y K^27 := by
  have h₀ : localJac (8*↑(5:ℕ)) (8*↑(6:ℕ)) P Q = MvPolynomial.C J*x K^81 := h.equation
  have he : y K*(MvPolynomial.C J*x K^81) = monomial (idx 81 1) J := by
    rw [monomial_pair,idx_left,idx_right,pow_one]
    ring
  change bracket 5 6 (view (5*5) P) (view (5*6) Q) = _
  rw [← transform (r := 5) (s := 6) h.hp h.hq,h₀,he,mon]
  norm_num [loc,monomial_pair]

end J2.ThreeEightyFour.Quintic
