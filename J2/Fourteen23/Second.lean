module

public import J2.Fourteen23.First
public import J2.GD.QuadraticVariation
public import J2.Seventeen.Move

/-! # The second variation is a quadratic field detected by the next moment -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

omit [IsAlgClosed K] in
theorem next_eq (h : localJac 4 6 P Q = x K^0*vertical (C J))
    (hp : coeffX P 1 = 0) :
    coeffX P 2*derivative (border Q)-3*derivative (coeffX P 2)*border Q+
    2*border P*derivative (coeffX Q 2)-2*derivative (border P)*coeffX Q 2 = 0 := by
  have hx := congrArg (fun U => coeffX U 2) h
  rw [coeffX_x_vertical] at hx
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hx
  norm_num [hp] at hx
  apply mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0)
  linear_combination hx

omit [IsAlgClosed K] in
theorem second_shape (hL : 2*A*derivative B-3*derivative A*B = C J)
    (hn : J ≠ 0) (h : D*derivative B-3*derivative D*B+
      2*A*derivative E-2*derivative A*E = 0)
    (ha : A.natDegree = 28) (hd : D.natDegree ≤ 29)
    (hA : X ∣ A) (hD : X^2 ∣ D) (hE : X ∣ E) :
    ∃ w c, Seventeen.Move A B D E w c := by
  obtain ⟨W,c,hW,h₁,h₂⟩ := GD.consecutive_variation (m := 2) (A := A) (B := B)
    (a := D) (b := E) (L := J) (by omega) (by norm_num;exact hL) hn (by norm_num;exact h)
    (by omega)
  norm_num at h₂
  have hw : X^2 ∣ W := by
    rw [← GD.xpow_cancel (f := 2*C J) (by simp [hn])]
    rw [show 2*C J*W = 2*C c*A^2-6*B*D+4*(A*E) by
      linear_combination -2*W*hL+3*B*h₁-A*h₂]
    apply dvd_add
    · exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA 2) _)
        (dvd_mul_of_dvd_right hD _)
    exact dvd_mul_of_dvd_right (by rw [sq]; exact mul_dvd_mul hA hE) _
  obtain ⟨U,hU⟩ := hw
  have hdU : U.natDegree = 0 := by
    by_cases hu : U = 0
    · simp [hu]
    rw [hU,natDegree_mul (pow_ne_zero _ X_ne_zero) hu,natDegree_X_pow] at hW
    omega
  have hr : W = C (U.coeff 0)*X^2 := by rw [← eq_C_of_natDegree_eq_zero hdU,hU,mul_comm]
  rw [hr] at h₁ h₂
  norm_num [derivative_mul,derivative_pow,map_ofNat] at h₁ h₂
  refine ⟨U.coeff 0,c,?_,?_⟩
  · apply mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0)
    linear_combination h₁
  apply mul_left_cancel₀ (by norm_num : (2:K[X]) ≠ 0)
  linear_combination h₂

theorem LocalQuiet.second_zero (h : LocalQuiet P Q f J) : coeffX (angP P) 2 = 0 := by
  obtain ⟨a,L,t,hL⟩ := h.terminal
  obtain ⟨_,_,he⟩ := h.source
  have h₁ := h.stationary.1
  have ht := h.tied
  have hd : X^2 ∣ coeffX (angP P) 2 := X_pow_dvd_iff.mpr (by
    intro j hj
    interval_cases j <;> exact gap ht.first (by decide))
  obtain ⟨w,c,hw⟩ := second_shape (A := border (angP P)) (B := border (angQ Q)) (J := L)
    t.eqn hL (next_eq he h₁) t.da (row_le ht.first (by decide))
    (X_dvd_iff.mpr (t.first _ (by decide) (by decide))) hd
    (X_dvd_iff.mpr (gap ht.second (by decide)))
  obtain ⟨u,hu⟩ := amp (A := border (angP P)) (by rw [t.da];decide) (X^3*border (angQ Q))
  have hn := h.amplitudes 3 (.inr rfl) u hu
  have hm := h.two.amplitude (by decide) (by decide) t.da (.inr rfl) (fun _ => h₁)
  rw [coeffX_vertical_mul,map_mul,border_vertical] at hm
  have he' := hw.read (by rw [t.da];decide) (j := 2) hu hm
  have hz : w = 0 := by
    by_contra hw'
    exact mul_ne_zero (mul_ne_zero (by norm_num : -(2*((2:ℕ):K)+5) ≠ 0) hw') hn
      (by rw [← he',mul_zero])
  rw [hw.first,hz,map_zero,zero_mul]

theorem Quiet.second_zero (h : Quiet P Q R f J) : coeffX (angP P) 2 = 0 :=
  h.localQuiet.second_zero

end J2.Fourteen23
