module

public import J2.FivePair.Angular
public import J2.GD.IntegralVariation
public import J2.TwoRoots.Bracket

/-! # Translation and the integral resonance of the first variation -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}

variable {A D T U₀ V₀ f₀ g₀ : K[X]} {u₀ : K}

theorem row_one (h : localJac 4 5 P Q = x K^0*vertical (C J)) :
    (4-↑(1:ℕ):K[X])*coeffX P 1*derivative (border Q)-5*derivative (coeffX P 1)*border Q+
      4*border P*derivative (coeffX Q 1)-(5-↑(1:ℕ):K[X])*derivative (border P)*coeffX Q 1 = 0 := by
  have hh := congrArg (fun Z => coeffX Z 1) h
  rw [coeffX_x_vertical] at hh
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hh
  norm_num at hh ⊢
  linear_combination hh

variable [CharZero K]

theorem translation (ha : A.natDegree = 20) (hu : U₀.natDegree < 20) (hn : J ≠ 0)
    (he : 4*A*derivative D-5*derivative A*D = C J)
    (hl : (4-↑(1:ℕ):K[X])*U₀*derivative D-5*derivative U₀*D+
      4*A*derivative V₀-(5-↑(1:ℕ):K[X])*derivative A*V₀ = 0) :
    ∃ a c : K, U₀+C a*derivative A = 0 ∧ V₀+C a*derivative D-C c*A = 0 := by
  let S := 5*D*U₀-4*A*V₀
  have ht : theta 2 1 A S = -(2:K[X])*C J*(X*U₀) := by
    apply variation_theta (i := 1) (r := 4) (s := 5) (by decide) <;>
      first | exact_mod_cast he | exact_mod_cast hl
  obtain ⟨c,hc⟩ := integral_part (N := S) (d := 0) (by omega : 0 < A.natDegree)
    (by decide : 0 < 2) (by
      rw [ht,show (-2:K[X])*C J = C (-2*J) by rw [map_mul,map_neg,map_ofNat]]
      refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
      rw [natDegree_X]; omega)
  let k := (S-C c*A^2).coeff 0
  have hk : S = C k+C c*A^2 := by
    unfold k
    rw [← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hc)]
    ring
  rw [hk,theta_eq] at ht
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ht
  have hα : C J*C (k/J) = C k := by rw [← map_mul,mul_div_cancel₀ _ hn]
  have hp : U₀+C (k/J)*derivative A = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num)
      (C_ne_zero.mpr hn)) X_ne_zero)
    linear_combination ht + 2*X*derivative A*hα
  refine ⟨k/J,-c/4,hp,?_⟩
  have hβ : 4*C (-c/4) = -C c := by
    rw [← map_ofNat C,← map_mul,show 4*(-c/4) = -c by ring,map_neg]
  apply mul_left_cancel₀ (mul_ne_zero (show (4:K[X]) ≠ 0 by norm_num)
    (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)))
  unfold S at hk
  linear_combination -hk + 5*D*hp + C (k/J)*he + hα - A^2*hβ

omit [CharZero K] in
theorem first_degree (hp : Low 20 P) : (coeffX (side 20 P) 1).natDegree < 20 := by
  have hd := degree hp 1
  by_contra! hle
  have he := show (coeffX (side 20 P) 1).natDegree = 20 by omega
  have hh : (coeffX (side 20 P) 1).coeff 20 = 0 := by
    rw [read_row hp,ite_eq_left (by decide),ite_eq_right (by decide)]
  nth_rw 2 [← he] at hh
  rw [coeff_natDegree,leadingCoeff_eq_zero] at hh
  rw [hh,natDegree_zero] at he
  contradiction

omit [CharZero K] in
theorem side_source (hp : Low 20 P) (hq : Low 25 Q)
    (hj : localJac 16 20 P Q = MvPolynomial.C J*x K^33) :
    localJac 4 5 (side 20 P) (side 25 Q) = x K^0*vertical (C (4*J)) := by
  have he := inward_source hp hq hj
  norm_num at he ⊢
  exact he

theorem correction (hp : Low 20 P) (hq : Low 25 Q)
    (hj : localJac 16 20 P Q = MvPolynomial.C J*x K^33) (hn : J ≠ 0)
    (h : TwoEighty.Five (border (side 20 P)) (border (side 25 Q)) f₀ g₀ u (4*J)) :
    ∃ a c : K, coeffX (side 20 P) 1+C a*derivative (border (side 20 P)) = 0 ∧
      coeffX (side 25 Q) 1+C a*derivative (border (side 25 Q))-C c*border (side 20 P) = 0 :=
  translation h.da (first_degree hp) (mul_ne_zero (by norm_num : (4:K) ≠ 0) hn)
    (by simpa using h.eqn) (row_one (side_source hp hq hj))

end J2.FivePair
