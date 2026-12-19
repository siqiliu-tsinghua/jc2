module

public import J2.ThreeEightyFour.AtlasLower

/-! # Duality for the two low equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial TwoForty.Fifteen

variable {K : Type*} [Field K] {A B P Q D E T F a b : K[X]} {q n i : ℕ} {c : K}

/-- Two multipliers for the equations of degrees at most 14 and 0. -/
structure Dual (a b : K[X]) : Prop where
  da : a.natDegree ≤ 21
  db : b.natDegree ≤ 35

def leftRow (a b A D : K[X]) :=
  4*X*a*A-3*(37*(b*D)-X*(derivative b*D+b*derivative D))

def rightRow (b A : K[X]) :=
  2*(37*(b*A)-X*(derivative b*A+b*derivative A))-X*b*derivative A

def squareRow (a b B E H : K[X]) :=
  (b*(B*derivative E-2*derivative B*E)-a*(B*H)).coeff 36

def quadratic (a b A D P Q : K[X]) :=
  squareRow a b (variation 2 A P) (variation 3 D Q) (variation 2 A Q)

private theorem parts (A P : K[X]) :
    (A*derivative P).coeff 36 = ((37*A-X*derivative A)*P).coeff 37 := by
  have h := coeff_derivative (A*P) 36
  rw [derivative_mul,coeff_add] at h
  rw [sub_mul,mul_assoc,mul_assoc,coeff_sub,coeff_ofNat_mul,coeff_X_mul]
  norm_num at h
  linear_combination h

theorem Lower.project (h : Lower q A D P T F) (d : Dual a b) :
    (leftRow a b A D*T).coeff 37+(rightRow b A*F).coeff 37+
      quadratic a b A D P P = 0 := by
  let B := variation 2 A P
  let E := variation 3 D P
  have ht : (a*delta A B T).coeff 36 = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le
      (Nat.lt_succ_of_le (Nat.add_le_add d.da h.short)))
  have hu : (b*secondRow A B T D E F).coeff 36 = 0 :=
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le
      (Nat.lt_succ_of_le (Nat.add_le_add d.db h.equation)))
  have hv := congrArg (fun g : K[X] => g.coeff 36) (show
      a*delta A B T+b*secondRow A B T D E F =
        (4*a*A*T-3*((b*D)*derivative T))+
        (2*((b*A)*derivative F)-b*derivative A*F)+
        (b*(B*derivative E-2*derivative B*E)-a*(B*B)) by
      unfold delta secondRow
      ring)
  rw [coeff_add,ht,hu,zero_add,coeff_add,coeff_add,coeff_sub,coeff_sub,coeff_ofNat_mul,
    coeff_ofNat_mul,parts,parts,derivative_mul,derivative_mul] at hv
  rw [leftRow,rightRow,sub_mul,sub_mul,
    show 4*X*a*A*T = X*(4*a*A*T) by ring,
    show X*b*derivative A*F = X*(b*derivative A*F) by ring,
    mul_assoc (3:K[X]),mul_assoc (2:K[X]),coeff_sub,coeff_sub,coeff_X_mul,coeff_X_mul,
    coeff_ofNat_mul,coeff_ofNat_mul]
  exact hv.symm

end J2.ThreeEightyFour.Atlas
