module

public import J2.Twin.Fifth
public import J2.Approx.Row

/-! # Homogeneous and inhomogeneous rows of a local Jacobian -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue
variable {K : Type*} [Field K] {P Q R T : Plane K} {m n i j l : ℕ} {E F : ℤ}

theorem coeffX_of_pad (P : Plane K) (i : ℕ) : coeffX (x K^i*P) i = border P := by
  simpa using coeffX_pad P i 0

theorem dvd_succ_of_coeffX (h : x K^i ∣ R) (hz : coeffX R i = 0) : x K^(i+1) ∣ R := by
  obtain ⟨T,rfl⟩ := h
  rw [coeffX_of_pad] at hz
  rw [pow_succ]
  exact mul_dvd_mul_left _ (x_dvd hz)

theorem dvd_raise (h : x K^m ∣ R) (hn : m ≤ n)
    (ht : ∀ i, m ≤ i → i < n → x K^i ∣ R → coeffX R i ≠ 0 → False) :
    x K^n ∣ R := by
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    have hh := ih (fun j hj hj' => ht j hj (by omega))
    exact dvd_succ_of_coeffX hh (by_contradiction (ht i hi (by omega) hh))

theorem localJac_row (E F : ℤ) (P : Plane K) (h : x K^i ∣ R) :
    coeffX (localJac E F P R) i = (E:Polynomial K)*border P*Polynomial.derivative (coeffX R i) -
      ((F-i:ℤ):Polynomial K)*coeffX R i*Polynomial.derivative (border P) := by
  obtain ⟨T,rfl⟩ := h
  have he := localJac_pad (show F-i ≤ F by omega) E P T
  rw [sub_sub_cancel,Int.toNat_natCast] at he
  rw [he,coeffX_of_pad,coeffX_of_pad,border_localJac]
  ring

theorem localJac_relation (hd : x K^i ∣ R) (hj : x K^n ∣ localJac E F P R) (hi : i < n) :
    RowRel E (F-i) (border P) (coeffX R i) := by
  have he := coeffX_vanish hj hi
  rwa [localJac_row _ _ _ hd,sub_eq_zero] at he

theorem zoom_order (hne : coeffX R i ≠ 0)
    (ht : x K^n ∣ zoom 1 1 R) :
    n ≤ i+(coeffX R i).rootMultiplicity 0 := by
  rw [row_order_zero]
  by_contra! hl
  have hu := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hne
  rw [coeffX_coeff,← entry_zoom 1 (by decide : 0 < 1)] at hu
  exact hu (x_dvd_entry ht (by omega) _)

theorem zoom_degree (R : Plane K) (i : ℕ) : (coeffX (zoom 1 1 R) i).natDegree ≤ i := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff,← slice_coeff,slice_zoom]
  exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

theorem zoom_diagonal (R : Plane K) (i : ℕ) :
    (coeffX (zoom 1 1 R) i).coeff i = (border R).coeff i := by
  rw [coeffX_coeff,border_coeff]
  simpa only [one_mul,zero_add,entry] using entry_zoom 1 (by decide : 0 < 1) R 0 i

end J2
