module

public import J2.TwoFiftyTwo.Twenty.Rigid

/-! # The first two coefficients of both extremal numerators at the heavy point -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V R : Plane K} {E r : ℕ} {δ b z J B : K}
  {f L G : Polynomial K} {Z : Plane K} {i k : ℕ}

theorem coeff_one_prod (A D : Polynomial K) :
    (A*D).coeff 1 = A.coeff 0*D.coeff 1+A.coeff 1*D.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i*D.coeff j)]
  simp [Finset.sum_range_succ]

theorem prod_jets (hf : X^i ∣ f) (hg : X^k ∣ G) :
    (f*G).coeff (i+k) = f.coeff i*G.coeff k ∧
    (f*G).coeff (i+k+1) = f.coeff i*G.coeff (k+1)+f.coeff (i+1)*G.coeff k := by
  obtain ⟨u,rfl⟩ := hf
  obtain ⟨v,rfl⟩ := hg
  rw [mul_mul_mul_comm,← pow_add]
  simp only [coeff_X_pow_mul',Nat.le_refl,le_add_iff_nonneg_right,Nat.zero_le,ite_true,Nat.sub_self,
    Nat.add_sub_cancel_left,coeff_one_prod,coeff_zero_eq_eval_zero,eval_mul,and_true]

theorem rigid_jets (hf : ∃ a : K, f = X^2*(X-C B)^4*C a) :
    B*(f.comp (X+C B)).coeff 5 = 2*(f.comp (X+C B)).coeff 4 := by
  obtain ⟨a,rfl⟩ := hf
  rw [mul_comp,mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,C_comp,
    add_sub_cancel_right,mul_comm ((X+C B)^2),mul_assoc]
  norm_num [coeff_X_pow_mul',coeff_mul_C,sq,coeff_one_prod,coeff_zero_eq_eval_zero]
  ring

structure Jets (Z : Plane K) (B : K) : Prop where
  first : B*entry Z 5 5 = 2*entry Z 5 4
  second : B*(entry Z 5 4*entry Z 7 1+entry Z 5 5*entry Z 7 0-
      2*entry Z 6 2*entry Z 6 3) =
    2*(entry Z 5 4*entry Z 7 0-entry Z 6 2^2)

theorem Cleared.jets [CharZero K] [IsAlgClosed K] (c : Cleared P Q Z B)
    (h : Frame P Q L B δ J) : Jets (center B Z) B := by
  obtain ⟨h₁,h₂⟩ := c.rigid h
  have ha := rigid_jets h₁
  have hb := rigid_jets h₂
  rw [← coeffX_center,coeffX_coeff,coeffX_coeff] at ha
  rw [minor,sub_comp,mul_comp,mul_comp,← coeffX_center,← coeffX_center,← coeffX_center,
    coeff_sub,coeff_sub] at hb
  have hu := TwoTwentyEight.weight_dvd (k := 14) (i := 5) (l := 4) (c.low h) (by decide)
  have hv := TwoTwentyEight.weight_dvd (k := 14) (i := 6) (l := 2) (c.low h) (by decide)
  obtain ⟨h₃,h₄⟩ := prod_jets hu (show X^0 ∣ coeffX (center B Z) 7 by simp)
  obtain ⟨h₅,h₆⟩ := prod_jets hv hv
  norm_num only at h₃ h₄ h₅ h₆
  rw [h₄,h₆,h₃,h₅] at hb
  simp only [coeffX_coeff] at hb
  exact ⟨ha,by linear_combination hb⟩

end J2.TwoFiftyTwo.Twenty
