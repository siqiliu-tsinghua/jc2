module

public import J2.Octuple380.Angle

/-! # Two scalar equations obtained by eliminating the large output -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open Polynomial IntegralAxis
variable {K : Type*} [Field K] {F G : Plane K} {a b c d u v w k t J : K}
    {A B D H I L V W M N f g T : K[X]} {i j n m : ℕ}

def resp (A D B I : K[X]) := 3*A*I-5*B*D
def aux (A D B I W H : K[X]) := 3*A^2*H - 4*A*B*I + (5*B^2-5*A*W)*D

theorem Equations.one (h : Equations A D B I W H J a b) :
    br 3 7 A (resp A D B I) = 3*A*(C (2*J*b)*X) - 7*B*(C J*X^2) := by
  rw [← h.first,← h.angle]
  norm_num [resp,br,derivative_mul]
  ring

theorem Equations.two (h : Equations A D B I W H J a b) :
    br 1 3 A (aux A D B I W H) = A^2*(C J*(C b^2+2*C a*X)) -
      2*A*B*(C (2*J*b)*X) + (3*B^2-2*A*W)*(C J*X^2) := by
  rw [← h.second,← h.first,← h.angle]
  norm_num [br,aux,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem System.first_bound [CharZero K] (h : System A D B I W H J a b) :
    (resp A D B I).natDegree ≤ 21 := by
  by_contra! he
  have hn := br_degree (i := 3) (l := 7) h.an (ne_zero_of_natDegree_gt he)
    (by rw [h.da]; omega)
  rw [h.one,h.da] at hn
  have hh : (3*A*(C (2*J*b)*X)-7*B*(C J*X^2)).natDegree ≤ 10 := by
    refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · rw [mul_assoc,← map_ofNat (C : K →+* K[X])]
      exact (natDegree_C_mul_le ..).trans ((natDegree_mul_le).trans (by
        have h₀ := natDegree_C_mul_le (2*J*b) X
        rw [natDegree_X] at h₀
        rw [h.da]
        omega))
    · rw [mul_assoc,← map_ofNat (C : K →+* K[X])]
      exact (natDegree_C_mul_le ..).trans ((natDegree_mul_le).trans (by
        have h₀ := natDegree_C_mul_le J (X^2)
        rw [natDegree_X_pow] at h₀
        rw [h.db]
        omega))
  omega

end J2.Octuple380
