module

public import J2.Eightfold.Tangent
public import J2.Residue.ReadTangent
public import J2.TwoRoots.Bracket
public import J2.Octuple.Local

/-! # The quadratic parameter of the first row at a terminal eightfold root -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {P Q U : Plane K} {m : ℕ} {J L : K} {H : K[X]}

omit [CharZero K] in
theorem first_row (h : localJac 2 3 P Q = MvPolynomial.C J) :
    coeffX P 1*derivative (border Q)-3*derivative (coeffX P 1)*border Q+
      2*border P*derivative (coeffX Q 1)-2*derivative (border P)*coeffX Q 1 = 0 := by
  have hh := congrArg (fun Z => coeffX Z 1) h
  rw [← vertical_C,← one_mul (vertical _),← pow_zero (x K),coeffX_x_vertical] at hh
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hh
  norm_num at hh
  linear_combination hh

omit [CharZero K] in
theorem first_degree_bound (hc : zoom 1 3 P = x K^m*U) :
    (coeffX U 1).natDegree ≤ m+1 ∧ (coeffX U 1).coeff (m+1) = (border P).coeff (m+1) ∧
    ∀ j : ℕ, ¬ m+1 ≡ j [MOD 3] → (coeffX U 1).coeff j = 0 := by
  have h (j : ℕ) : (coeffX U 1).coeff j = entry (zoom 1 3 P) (m+1) j := by
    rw [coeffX_coeff,hc,← slice_coeff,← slice_coeff,slice_x_pow_mul,add_comm m,coeff_X_pow_mul]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_,?_,?_⟩
  · intro j hj
    rw [h,← slice_coeff,slice_zoom]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)
  · rw [h,border_coeff,← entry,← entry_zoom 1 (by decide : 0 < 3) P 0,
      Nat.mul_zero,zero_add,one_mul]
  intro j hj
  rw [h]
  exact entry_zoom_zero P (by decide : 0 < 3) (by simpa using hj)

theorem param (hf : border P = X^16*H^2)
    (t : Tie P Q 2 3 8 1 3) (hj : localJac 6 9 P Q = MvPolynomial.C J*x K^13)
    (h : EndForm 2 3 8 3 (initialCol P 1 3 16) (initialCol Q 1 3 24) (H.eval 0) L)
    (hn : L ≠ 0) (hu : H.eval 0 ≠ 0) :
    let A := initialCol P 1 3 16
    let B := initialCol Q 1 3 24
    ∃ a b : K, 15*a*H.eval 0 = (derivative H).eval 0 ∧
      coeffX (Cluster.focus 1 3 16 P) 1 = C a*(2*X^2*derivative A-2*X*A) ∧
      coeffX (Cluster.focus 1 3 24 Q) 1 = C a*(2*X^2*derivative B-3*X*B)+C b*A := by
  have hp : zoom 1 3 P = x K^16*Cluster.focus 1 3 16 P := by
    have ht := t.first
    rw [← Nat.cast_mul] at ht
    exact zoom_eq ht
  have hq : zoom 1 3 Q = x K^24*Cluster.focus 1 3 24 Q := by
    have ht := t.second
    rw [← Nat.cast_mul] at ht
    exact zoom_eq ht
  obtain ⟨hd,he,hg⟩ := first_degree_bound hp
  have hg' := (first_degree_bound hq).2.2
  have h₀ : localJac 2 3 (Cluster.focus 1 3 16 P) (Cluster.focus 1 3 24 Q) =
      MvPolynomial.C (3*J) := by
    have hx := inward_source t.first t.second (n:=13) hj
    norm_num [Cluster.focus] at hx ⊢
    exact hx
  have hl := first_row h₀
  have hz := h.first 0 (by decide) (by decide)
  have hn' := h.eqn
  norm_num at hn'
  obtain ⟨a,b,h₁,h₂⟩ := tangent (by rw [h.da];decide) hz
    (by rw [h.da];exact hd) (X_pow_dvd_iff.mpr (by
      intro i hi
      interval_cases i <;> exact hg _ (by decide)))
    (X_dvd_iff.mpr (hg' _ (by decide))) hn hn' hl
  refine ⟨a,b,?_,h₁,h₂⟩
  rw [h₁,hf,show 16+1 = 17 by decide,coeff_C_mul,coeff_sub,mul_assoc,mul_assoc,
    coeff_ofNat_mul,coeff_ofNat_mul,show 17 = 15+2 by decide,coeff_X_pow_mul,
    coeff_X_mul,coeff_derivative,show 16 = 2*8 by decide,h.leadA,
    show 15+2 = 1+16 by decide,coeff_X_pow_mul] at he
  have hh := congrArg (eval (0:K)) (derivative_pow H 2)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hh
  norm_num at he hh
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K) ≠ 0 by norm_num) hu)
  linear_combination he + hh

end J2.Eightfold
