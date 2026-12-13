module

public import J2.TwoTwenty.Scalar

/-! # The variance on a normalized root of the leading row -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K]
local notation "D" => GD.radial

def transportRoot (k U V : Polynomial K) := V*k-U*D k

def correction (c : K) (k U V : Polynomial K) :=
  25*U*(5*transportRoot k U V-D (transportRoot k U V))-30*(C c*X^2)*k

theorem D_power (k : Polynomial K) (j : ℕ) :
    D (k^(j+1)) = ((j:Polynomial K)+1)*k^j*D k := by
  rw [GD.radial,derivative_pow,C_eq_natCast,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    GD.radial]
  ring

theorem action_root (j : ℕ) (U V k : Polynomial K) :
    action (j+1) U V (k^(j+1)) =
      ((j:Polynomial K)+1)*k^j*transportRoot k U V := by
  rw [action,transportRoot,D_power,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem correction_flow (j : ℕ) (k U V : Polynomial K) (c : K) :
    centered (j+1) c U V (k^(j+1)) =
      ((j:Polynomial K)+1)^2*(k^j)^2*k*correction c k U V := by
  have he : k*D (k^j) = (j:Polynomial K)*k^j*D k := by
    rw [GD.radial,GD.radial,mul_left_comm,scaled_derivative_pow]
    ring
  have hz : D ((j:Polynomial K)+1) = 0 := by simp [GD.radial]
  simp only [centered,action_root,flow,correction,Nat.cast_add,Nat.cast_one]
  rw [D_mul,D_mul ((j:Polynomial K)+1),hz,pow_succ k j]
  unfold transportRoot
  linear_combination -25*((j:Polynomial K)+1)^2*U*k^j*(V*k-U*D k)*he

theorem variance_root (j : ℕ) (k U V T : Polynomial K) (c : K) :
    ((↑(j+1:ℕ)):Polynomial K)*k^(j+1)*operator (j+1) 5 0 (k^(j+1)) T +
        X^21*centered (j+1) c U V (k^(j+1)) =
      (((j:Polynomial K)+1)^2*(k^j)^2*k)*
        (k*D T-5*D k*T+X^21*correction c k U V) := by
  rw [correction_flow,operator,D_power,pow_succ k j]
  push_cast
  ring

end J2.TwoTwenty
