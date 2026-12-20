module

public import J2.Five400.Remainder

/-! # Scalar rows of the polynomial Jacobian and quotient -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


omit [CharZero K] [IsAlgClosed K]

def bracket (n : ℕ) (A B : ℕ → K) : K :=
  ∑ j ∈ Finset.range (n+1), (3*↑(n-j:ℕ)-4*(j:K))*A j*B (n-j)

theorem bracket_coeff (A B : K[X]) (n : ℕ) :
    bracket n A.coeff B.coeff = (X*(3*A*derivative B-4*derivative A*B)).coeff n := by
  have he : X*(3*A*derivative B-4*derivative A*B) =
      3*(A*GD.radial B)-4*(GD.radial A*B) := by unfold GD.radial; ring
  rw [he,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i*(GD.radial B).coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (GD.radial A).coeff i*B.coeff j),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [radial_coeff,radial_coeff]
  ring

theorem Leading.row (h : Leading A B 1 1 J) (n : ℕ) :
    bracket n A.coeff B.coeff = if n = 1 then J else 0 := by
  have he := h.pair.eqn
  norm_num at he
  rw [bracket_coeff,he,mul_comm,show C J*X = C J*X^1 by rw [pow_one],coeff_C_mul_X_pow]

theorem Leading.a9 (h : Leading A B 1 1 J) : A.coeff 9 = 1 := by
  rw [h.pair.leadA,one_pow]

theorem Leading.b12 (h : Leading A B 1 1 J) : B.coeff 12 = 1 := by
  rw [h.pair.leadB,one_pow]

theorem convolution (he : B = A*D+W) (n : ℕ) :
    B.coeff n = (∑ j ∈ Finset.range (n+1), A.coeff j*D.coeff (n-j)) + W.coeff n := by
  rw [he,coeff_add,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i*D.coeff j)]
end J2.Five400
