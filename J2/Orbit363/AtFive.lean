module

public import J2.Orbit363.Rules

/-! # The moving quadratic coordinate of the quintuple pole -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

def atFive (z a : K) (W : Plane K) := Residue.test 2 1 z a (zoom 2 1 W)

@[simp] theorem atFive_x : atFive z a W (x K) = x K := by simp [atFive,Residue.test]

@[simp] theorem atFive_C : atFive z a W (MvPolynomial.C t) = MvPolynomial.C t :=
  subst_C ..

@[simp] theorem atFive_origin : border (atFive z a W (y K)) = C z := by
  simp [atFive,Residue.test]

@[simp] theorem atFive_top :
    border (atFive z a W (cubic b α β)) = C z^3 := by simp [cubic]

@[simp] theorem atFive_line :
    border (atFive z a W (line b α β t)) = C z^3 := by simp [line]

@[simp] theorem atFive_tail :
    border (atFive z a W (tail b α β)) = C α*C z := by simp [tail]

theorem drop_y (hz : z ≠ 0) (he : atFive z a W (y K)*G = x K^n*H) (hH : border H = C z*A) :
    ∃ U, G = x K^n*U ∧ border U = A := by
  obtain ⟨U,hU⟩ := x_pow_cancel (atFive_origin.trans_ne (C_ne_zero.mpr hz)) (show
    x K^n ∣ atFive z a W (y K)*G from ⟨_,he⟩)
  rw [hU,mul_left_comm] at he
  have hh := congrArg border (mul_left_cancel₀ (pow_ne_zero n
    (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) he)
  rw [map_mul,atFive_origin,hH] at hh
  exact ⟨_,hU,mul_left_cancel₀ (C_ne_zero.mpr hz) hh⟩

variable [CharZero K]

theorem first_drop (hz : z ≠ 0) (b α β a : K) (W : Plane K) :
    ∃ θ : K, ∃ U : Plane K, atFive z a W (first b α β (4*z^2*a) z) = x K^2*U ∧
      border U = C (4*z^3)*(X+C θ) := by
  let M := y K+zoom 2 1 W
  let D := MvPolynomial.C a+x K*M
  let Y := atFive z a W (y K)
  let Z := atFive z a W (tail b α β)
  have he : Y = MvPolynomial.C z+x K*D := by
    simp [Y,atFive,Residue.test,M,D]
    ring
  let U := 4*MvPolynomial.C z^3*M+6*MvPolynomial.C z^2*D^2+
    4*MvPolynomial.C z*x K*D^3+x K^2*D^4-4*MvPolynomial.C z^2*MvPolynomial.C a*D+Z*Y
  refine ⟨(border W).eval 0+(2*z^2*a^2+α*z^2)/(4*z^3),U,?_,?_⟩
  · rw [first,line,tail_id]
    simp only [map_sub,map_mul,map_add,map_pow,atFive_x,atFive_C,map_ofNat]
    change Y*(Y^3+x K^2*Z-4*MvPolynomial.C z^2*MvPolynomial.C a*x K)-MvPolynomial.C z^4 =
      x K^2*U
    unfold U
    rw [he]
    unfold D
    ring
  have hh : border M = X+C ((border W).eval 0) := by
    rw [show M = y K+zoom 2 1 W from rfl,map_add,border_y,zoom_border (by decide) (by decide)]
  have hd : border D = C a := by simp [D]
  have h₀ : (4:K)*z^3 ≠ 0 := by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
  conv_rhs => rw [map_add,← add_assoc,mul_add,mul_comm (C (4*z^3)) (C _),← map_mul,div_mul_cancel₀ _ h₀]
  unfold U
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,border_C,border_x,hh,hd,
    show border Y = C z from atFive_origin,show border Z = C α*C z from atFive_tail]
  ring

end J2.Orbit363
