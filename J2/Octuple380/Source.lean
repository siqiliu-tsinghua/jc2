module

public import J2.Octuple380.Quadratic
public import J2.Local.Unpad

/-! # Reindexing the quadratic source at the terminal edge -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J : K} {i j m n k e l : ℕ}

def side := dir (-1) 3
def turn (n : ℕ) (P : Plane K) := reindex side n 1 P
def line (b c : K) : Plane K := y K+C c*x K+C b*x K^2
def layer (b c : K) (n : ℕ) (P : Plane K) := subst (x K) (line b c) (turn n P)

theorem chartJac [CharZero K] (h : Ready P Q a b c J f) (d e : K) :
    jac (openChart d b e 57 P) (openChart d b e 95 Q) =
      C (J/2)*(x K+curve d b e (y K)) := by
  have hh := chart_source (p := 2) (by decide) (E := 57) (D := 95) h.first h.second
    h.gridP h.gridQ h.source (k := 1) (by decide)
  norm_num at hh
  rw [openChart,openChart,jac_subst,hh,map_mul,subst_C,subst_x]
  simp [jac,curve,x,y]

variable {e : K}

theorem raw (hp : Bound side U 3) (hq : Bound side V 5)
    (hj : jac U V = C J*(x K+curve d b e (y K))) :
    localJac 3 5 (turn 3 U) (turn 5 V) =
      C (-(J*d))*y K^2 + x K^3*
        (C (2*J*d*b)*y K - C (J*(d*b^2+e))*x K^3 - C J*x K^4) := by
  have hw : side = inward (-3) 1 := by simp [side,inward]
  have he : localJac 0 0 U V = C (-(J*d))*(x K^1*y K^2) +
      C (2*J*d*b)*(x K^1*y K^1) - C (J*(d*b^2+e))*(x K^1*y K^0) -
      C J*(x K^2*y K^0) := by
    simp only [localJac,radial,Int.cast_zero,zero_mul,map_mul,map_add,map_pow,map_neg,
      map_ofNat]
    simp only [jac,curve] at hj
    linear_combination -x K*hj
  rw [hw] at hp hq
  have ht := reindex_inward hp hq 0 0
  rw [← hw,he,Int.cast_one,one_mul,one_mul,zero_add,zero_add] at ht
  change localJac 3 5 (reindex side 3 1 U) (reindex side 5 1 V) = reindex side 5 1 _ at ht
  simp only [turn,Nat.cast_ofNat]
  rw [ht,map_sub,map_sub,map_add,reindex_xy,reindex_xy,reindex_xy,reindex_xy]
  norm_num [side]
  ring

theorem source (hp : Bound side U 3) (hq : Bound side V 5)
    (hj : jac U V = C J*(x K+curve d b e (y K))) (u v : K) :
    ∃ S, localJac 3 5 (layer u v 3 U) (layer u v 5 V) =
      C (-(J*d))*line u v^2 + x K^3*S := by
  rw [layer,layer,localJac_subst_y,raw hp hq hj]
  have hh : pderiv 1 (line u v) = 1 := by simp [line,x,y]
  rw [hh,mul_one,map_add,map_mul,map_pow,subst_C,subst_y,map_mul,map_pow,subst_x]
  exact ⟨_,rfl⟩

end J2.Octuple380
