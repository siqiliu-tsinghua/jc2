module

public import J2.LightEight.Cubic

/-! # A recurrence for moments in the two translated variables -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}

namespace MomentAt
variable (w : K) (k i j : ℕ) (a : K) (P Q W : K[X])

def evalM (w : K) (k i j : ℕ) (P : K[X]) := rho k (axis w^i*mid w^j*P)

theorem start : rho k P = evalM w k 0 0 (P*1) := by simp [evalM]
theorem left : evalM w k i j (axis w*P) = evalM w k (i+1) j P := by
  unfold evalM
  rw [pow_succ]
  congr 1
  ring

theorem right : evalM w k i j (mid w*P) = evalM w k i (j+1) P := by
  rw [evalM,evalM,pow_succ,mul_assoc,mul_assoc,mul_assoc]

theorem inc : evalM w k i j ((P+Q)*W) = evalM w k i j (P*W)+evalM w k i j (Q*W) := by
  simp only [evalM,add_mul,mul_add,map_add]

theorem dec : evalM w k i j ((P-Q)*W) = evalM w k i j (P*W)-evalM w k i j (Q*W) := by
  simp only [evalM,sub_mul,mul_sub,map_sub]

theorem lower : evalM w (k+1) i j (span K*P) = evalM w k i j P := by
  rw [evalM,mul_left_comm,rho_lower,evalM]

theorem scale : evalM w k i j (C a*P) = a*evalM w k i j P := by
  rw [evalM,mul_left_comm,rho_C,evalM]

theorem num (m : ℕ) [m.AtLeastTwo] :
    evalM w k i j (ofNat(m)*P) = ofNat(m)*evalM w k i j P := by
  rw [← map_ofNat (C : K →+* K[X]),scale]

theorem stop : evalM w 0 i j P = 0 := rho_zero _
theorem zero : evalM w k i j (0:K[X]) = 0 := by simp [evalM]

def mon (w : K) (k i j : ℕ) := rho k (axis w^i*mid w^j)

theorem fin : evalM w k i j (1:K[X]) = mon w k i j := by simp [evalM,mon]
theorem nil : mon w 0 i j = 0 := rho_zero _

theorem mixed : mon w (k+1) (i+1) (j+1) =
    mon w k i j-prod w*mon w (k+1) i j := by
  have hh : axis w^(i+1)*mid w^(j+1) = span K*(axis w^i*mid w^j)-C (prod w)*(axis w^i*mid w^j) := by
    rw [pow_succ,pow_succ,← sub_mul,← cross]
    unfold axis
    ring
  rw [mon,hh,map_sub,rho_lower,rho_C,mon,mon]

theorem pureY : mon w (k+1) 0 (j+2) =
    mon w k 0 j+gap w*mon w (k+1) 0 (j+1)-prod w*mon w (k+1) 0 j := by
  have hh : mid w^(j+2) = span K*mid w^j+C (gap w)*mid w^(j+1)-C (prod w)*mid w^j := by
    have he : mid w^2 = span K+C (gap w)*mid w-C (prod w) := by
      simp only [gap,mid,prod,span,map_sub,map_mul,map_ofNat,map_one]
      ring
    rw [pow_add,he,pow_succ]; ring
  simp only [mon,pow_zero,one_mul,hh,map_sub,map_add,rho_lower,rho_C]

theorem pureZ : mon w (k+1) (i+2) 0 =
    mon w k i 0-gap w*mon w (k+1) (i+1) 0-prod w*mon w (k+1) i 0 := by
  have hh : axis w^(i+2) = span K*axis w^i-C (gap w)*axis w^(i+1)-C (prod w)*axis w^i := by
    have he : axis w^2 = span K-C (gap w)*axis w-C (prod w) := by
      simp only [gap,axis,prod,span,map_sub,map_mul,map_ofNat,map_one]
      ring
    rw [pow_add,he,pow_succ]; ring
  simp only [mon,pow_zero,mul_one,hh,map_sub,rho_lower,rho_C]

theorem constant : mon w (k+1) 0 0 = 0 := by
  simp only [mon,pow_zero,mul_one]
  exact rho_short (by rw [natDegree_one]; omega)

theorem y1 : mon w 1 0 1 = 1 := by simp [mon,residue_one,mid]
theorem z1 : mon w 1 1 0 = 1 := by simp [mon,residue_one,axis]
theorem y0 : mon w (k+2) 0 1 = 0 := by
  simp only [mon,pow_zero,pow_one,one_mul]
  exact rho_short (by have := mid_degree w; omega)
theorem z0 : mon w (k+2) 1 0 = 0 := by
  simp only [mon,pow_zero,pow_one,mul_one]
  exact rho_short (by rw [axis,natDegree_X_sub_C]; omega)

end MomentAt

end J2.LightEight
