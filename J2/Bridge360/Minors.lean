module

public import J2.Minors.Bound
public import J2.MomentOrder.Lower
public import J2.SeventeenLink.Gap

/-! # A minor at the second root determines ten terms of the ratio -/

@[expose] public section
noncomputable section
namespace J2.Bridge360
open Polynomial Residue Poles
open scoped Classical

open SeventeenLink
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V B R W H T G : Plane K} {z b v J : K} {f F : K[X]} {i j m k : ℕ} {M : ℕ → ℕ → K}
variable {A D : ℕ → K[X]}

theorem remove_factor (h : Source U V 60 90 3)
    (p : ∀ j : ℕ, Hankel.Read U (y K^j*V) B 12 2000 (A j)) :
    ∃ D : ℕ → K[X], ∀ j, A j = X^35*D j := by
  have hd (j : ℕ) : X^35 ∣ A j := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_contra hn
    have := (p j).weight (by decide) ((MomentOrder.ratio_of_source h).multiply _)
      (by decide) (by omega) hn
    omega
  exact Classical.axiomOfChoice hd

theorem pair_order (h : Source U V 60 90 3)
    (p : ∀ j : ℕ, Hankel.Read U (y K^j*V) B 12 2000 (A j))
    (hd : ∀ j, A j = X^35*D j) (hj : j ≤ 14) :
    X^10 ∣ D 3*D (j+1) - D j*D 4 := by
  let I : Fin 2 → ℕ := ![0,1]
  let L : Fin 2 → ℕ := ![3,j]
  have t : Minors.Table U V B 12 2000 14 A := fun a _ => p a
  have ho : X^80 ∣ (Minors.block A I L).det := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_contra hn
    have he := t.order (by decide) (MomentOrder.ratio_of_source h) (by decide)
      (by omega) (I := I) (J := L) (fun r => by fin_cases r <;> decide)
      (fun s => by fin_cases s <;> simp [L,hj]) hn
    unfold Minors.Order at he
    omega
  rw [Matrix.det_fin_two] at ho
  change X^80 ∣ A (0+3)*A (1+j) - A (0+j)*A (1+3) at ho
  rw [zero_add,zero_add,add_comm 1 j,hd,hd,hd,hd] at ho
  apply (mul_dvd_mul_iff_left (pow_ne_zero 70 (X_ne_zero (R := K)))).mp
  rw [← pow_add]
  convert ho using 1
  change X^70*(D 3*D (j+1) - D j*D 4) =
    X^35*D 3*(X^35*D (j+1)) - X^35*D j*(X^35*D 4)
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem ratio (hu : (D 3).coeff 0 ≠ 0)
    (h : ∀ j ≤ 14, X^10 ∣ D 3*D (j+1) - D j*D 4) :
    ∃ g, ∀ j ≤ 14, X^10 ∣ D (j+1) - g*D j := by
  have hc : IsCoprime X (D 3) := by
    simpa using coprime_linear (by rwa [← coeff_zero_eq_eval_zero] : (D 3).eval 0 ≠ 0)
  obtain ⟨a,b,hb⟩ : IsCoprime (X^10) (D 3) := hc.pow_left
  refine ⟨b*D 4,?_⟩
  intro j hj
  obtain ⟨q,hq⟩ := h j hj
  refine ⟨a*D (j+1)+b*q,?_⟩
  linear_combination b*hq - D (j+1)*hb

end J2.Bridge360
