module

public import J2.Split360.Arc

/-! # Exact order at the shallow root -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

omit [IsAlgClosed K] in
theorem light (h : ∀ i j : ℕ, i+2*j < 30 → entry P i j = 0)
    (h₀ : (border P).coeff 15 ≠ 0) (h₂ : entry P 2 14 ≠ 0) :
    X^29 ∣ Z P ∧ (Z P).coeff 29 ≠ 0 ∧ X^58 ∣ U4 P := by
  have ho (i k : ℕ) (hk : i+2*k ≤ 31) : X^k ∣ coeffX P i :=
    X_pow_dvd_iff.mpr fun j hj => by rw [coeffX_coeff];exact h _ _ (by omega)
  obtain ⟨A,ha,ha'⟩ := factor (ho 0 15 (by decide))
  obtain ⟨B,hb,_⟩ := factor (ho 1 15 (by decide))
  obtain ⟨D,hd,hd'⟩ := factor (ho 2 14 (by decide))
  obtain ⟨E,he,_⟩ := factor (ho 3 14 (by decide))
  obtain ⟨F,hf,_⟩ := factor (ho 4 13 (by decide))
  have hZ : Z P = X^29*(45*A*D-22*X*B^2) := by rw [Z,quad,ha,hb,hd]; ring
  rw [coeffX_zero] at ha'
  rw [coeffX_coeff] at hd'
  rw [ha'] at h₀
  rw [hd'] at h₂
  rw [hZ]
  refine ⟨dvd_mul_right _ _,?_,⟨10125*A^3*F-9450*X*A^2*B*E-4725*A^2*D^2+
    9135*X*A*B^2*D-2233*X^2*B^4,?_⟩⟩
  · rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
    norm_num [h₀,h₂]
  rw [U4,fourth,ha,hb,hd,he,hf];ring

theorem Board.atLight (h : Board P Q T b e u v J) :
    let R := topY 45 (MvPolynomial.C u*P)
    X^29 ∣ (Z R).comp (X+C e) ∧ ((Z R).comp (X+C e)).coeff 29 ≠ 0 ∧
    X^58 ∣ (U4 R).comp (X+C e) := by
  have h₀ := h.light_value
  have hv := Split360.light h.shallow.1 h₀.1 h₀.2
  rw [(Split360.centered _ e).1,(Split360.centered _ e).2] at hv
  exact hv

end J2.Split360
