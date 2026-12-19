module

public import J2.ThreeEightyFour.TwelveSix
import J2.Quintic.Shift

/-! # Three coefficients of the Jacobian of the even pair -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {T B N D E S R : K[X]}


open MvPolynomial in
def twist (T : K[X]) (n : ℕ) (P : Plane K) : Plane K :=
  vertical T*pderiv 1 P - n*vertical (derivative T)*P

omit [CharZero K] [IsAlgClosed K] in
private theorem pd_nat (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (OfNat.ofNat n : Plane K) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* Plane K) n,MvPolynomial.pderiv_C]

def cleared (T : K[X]) (P Q : Plane K) : Plane K :=
  radial 8 P * twist T 3 Q - twist T 2 P * radial 12 Q

omit [CharZero K] [IsAlgClosed K] in
theorem clear_pair (T : K[X]) (P Q : Plane K) :
    cleared T (vertical T^2*P) (8*(vertical T^3*Q)) =
      8*vertical T^6*localJac 8 12 P Q := by
  simp [cleared, twist, localJac, radial, vertical_dy, vertical_dx, pd_nat (K := K) 0, pd_nat (K := K) 1]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem clear_cubic (T D : K[X]) (A M : Plane K) :
    cleared T (A^2+x K^6*M) (cubicPart A M (vertical D)) =
      3*x K^12*(4*M*(radial 2 M * twist T 1 A - twist T 2 M * radial 4 A) +
        twist T 3 (vertical D^2)*(2*A*radial 4 A+x K^6*radial 2 M)) := by
  simp [cleared, twist, radial, cubicPart, vertical_dx, pd_nat (K := K) 0, pd_nat (K := K) 1]
  ring

def lastFactor (B D E : K[X]) := 2*E-D*B

def equation (T R : K[X]) := 7*derivative T*R-2*T*derivative R

def linearRow (T B N D E : K[X]) :=
  D*(-3*B^2*D*derivative T+2*B^2*T*derivative D+6*B*E*derivative T-
    2*B*T*derivative E-8*D*N*derivative T+2*D*T*derivative N+
    2*E*T*derivative B+4*N*T*derivative D) -
  2*E*(B*T*derivative D+2*(T*derivative E-2*derivative T*E))

def constantRow (T B N D E : K[X]) :=
  D*(-6*B*D*N*derivative T+4*B*N*T*derivative D-3*D^2*derivative T+
    2*D*T*derivative D-4*E*N*derivative T+4*E*T*derivative N) -
  4*B*E*(T*derivative E-2*derivative T*E)

set_option maxHeartbeats 1600000 in
omit [CharZero K] [IsAlgClosed K] in
theorem three_rows (T B N D E : K[X]) :
    cleared T (squarePart T B N^2+x K^6*tailPart T D E)
        (cubicPart (squarePart T B N) (tailPart T D E) (vertical D)) =
      x K^14*vertical (12*T^6*equation T (D*lastFactor B D E)) +
      x K^16*vertical (12*T^4*linearRow T B N D E) +
      x K^18*vertical (6*T^2*constantRow T B N D E) := by
  rw [clear_cubic]
  simp [squarePart,tailPart,radial,twist,vertical_dx,vertical_dy,equation,lastFactor,
    derivative_mul,linearRow,constantRow,map_ofNat]
  ring

omit [IsAlgClosed K] in
theorem EvenPair.rows (h : EvenPair P Q T B N D E J) :
    3*equation T (D*lastFactor B D E) = 2*C J ∧ linearRow T B N D E = 0 ∧
    constantRow T B N D E = 0 := by
  have t := clear_pair T P Q
  rw [h.source,h.quart,h.sext,three_rows,
    show 8*vertical T^6*(MvPolynomial.C J*x K^14) =
      x K^14*vertical (8*T^6*C J) by simp [map_ofNat]; ring] at t
  have t₂ := congrArg (fun A => coeffX A 14) t
  have t₁ := congrArg (fun A => coeffX A 16) t
  have t₀ := congrArg (fun A => coeffX A 18) t
  simp only [coeffX_add,coeffX_x_vertical] at t₂ t₁ t₀
  norm_num [h.nz] at t₂ t₁ t₀
  refine ⟨?_,t₁,t₀⟩
  apply mul_left_cancel₀ (show 4*T^6 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ h.nz))
  linear_combination t₂

end J2.ThreeEightyFour.Twelve
