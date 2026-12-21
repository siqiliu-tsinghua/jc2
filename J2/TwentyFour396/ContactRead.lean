module

public import J2.TwentyFour396.LiftCube
public import J2.TwentyFour396.Root
import J2.TwoRoots.Bracket
import J2.Quartic.Plane

/-! # Reading the cube and the motion at the zero site -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {b w c A B h D : K}

theorem cube_rows (hq : border Q = joint b) (hd : x K^6 ∣ turned P-Q^3) :
    Cubic (coeffX P) (coeffX (turned Q)) := by
  have ht (n : ℕ) : Agree 6 (coeffX P n) (coeffX (turned Q^3) n) := by
    apply Agree.of_coeff
    intro i hi
    have hh := coeffX_eq hd hi
    rw [turned_row] at hh
    rw [coeffX_coeff,← slice_coeff,hh,← map_pow,turned_row,slice_coeff,coeffX_coeff]
  constructor
  · rw [turned_row,slice_coeff,← coeffX_coeff,coeffX_zero,hq]
    simp [joint]
  · simpa only [coeffX_zero,map_pow] using ht 0
  · rw [← cube_one]; exact ht 1
  · rw [← cube_two]; exact ht 2
  · rw [← cube_three]; exact ht 3

open MvPolynomial in
theorem dx_move (P : Plane K) (c A B : K) :
    pderiv 0 (move c A B P) = move c A B (pderiv 0 P) +
      move c A B (pderiv 1 P)*(MvPolynomial.C A+2*MvPolynomial.C B*x K) := by
  rw [move,pderiv_subst]
  simp [walk,x,y,sq]
  left
  ring

theorem move_first (P : Plane K) (c A B : K) :
    (coeffX (move c A B P) 1).eval 0 = (coeffX P 1).eval c+
      (derivative (border P)).eval c*A := by
  rw [← border_dx,dx_move,map_add,map_mul,move_border,move_border,border_dx,border_dy]
  simp [eval_comp]

theorem move_second (P : Plane K) (c A B : K) :
    2*(coeffX (move c A B P) 2).eval 0 = 2*(coeffX P 2).eval c+
      2*A*(derivative (coeffX P 1)).eval c+A^2*(derivative (derivative (border P))).eval c+
        2*B*(derivative (border P)).eval c := by
  let V := MvPolynomial.C A+2*MvPolynomial.C B*x K
  have h₀ : coeffX V 0 = C A := by simp [V]
  have h₁ : coeffX V 1 = 2*C B := by
    rw [← border_dx]
    simp [V,x,map_ofNat]
  have he := congrArg (eval 0) (coeffX_dx (move c A B P) 1)
  rw [dx_move,coeffX_add,coeffX_mul] at he
  change eval 0 (_+∑ l ∈ Finset.range (1+1), _ * coeffX V (1-l)) = _ at he
  norm_num [Finset.sum_range_succ,h₀,h₁,move_first,move_border,eval_comp,coeffX_dx,
    coeffX_dy,border_dy,border_dx] at he
  linear_combination -he

variable [CharZero K]

theorem read_contact (hw : w ≠ 1) (hz : w ≠ 0)
    (hp : Bound light (move (-1) (first (-1) h) (second (-1) h D) P) (-24))
    (hq : border Q = joint (1-w)⁻¹) (hd : x K^6 ∣ P-Q^3) :
    Contact (coeffX Q) (1-w)⁻¹ h D := by
  have hs : Simple (border (move (-1) (first (-1) h) (second (-1) h D) Q)) := by
    rw [move_border,hq]
    exact joint_simple_left hw hz
  have hv (i : ℕ) (hi : i < 3) :
      (coeffX (move (-1) (first (-1) h) (second (-1) h D) Q) i).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero,← X_dvd_iff]
    exact early_dvd hp hs (move_dvd hd _ _ _) (by omega) hi
  have h₁ := hv 1 (by decide)
  have h₂ := congrArg (fun t : K => 2*t) (hv 2 (by decide))
  rw [move_first,hq] at h₁
  change 2*_ = 2*(0:K) at h₂
  rw [move_second,hq] at h₂
  norm_num [joint,derivative_mul,first,second] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination -h₂ / 2 -4*h*h₁

theorem root_of_sites (hw : w ≠ 1) (hz : w ≠ 0) (hp : Bound heavy P (-21))
    (ht : border P = X^21*joint (1-w)⁻¹^3)
    (hl : Bound light (move (-1) h D P) (-24))
    (hr : ∃ A B, Bound light (move (w-1) A B P) (-24)) :
    ∃ Q, border Q = joint (1-w)⁻¹ ∧ x K^6 ∣ turned (scaled 3 P)-Q^3 ∧
      Cubic (coeffX (scaled 3 P)) (coeffX (turned Q)) ∧ Contact (coeffX Q) (1-w)⁻¹ h D := by
  obtain ⟨A,B,hr⟩ := hr
  have hu := scaled_light hp (show (-1:K) ≠ 0 by simp) hl
  have hv := scaled_light hp (sub_ne_zero.mpr hw) hr
  have hs : border (turned (scaled 3 P)) = joint (1-w)⁻¹^3 := by
    rw [← coeffX_zero,turned_row]
    ext n
    rw [slice_coeff,← coeffX_coeff]
    exact scaled_border (r := 3) hp ht n
  obtain ⟨Q,hq,hd⟩ := build_cube hw hz hs hu hv (by decide : 5 < 6)
  exact ⟨Q,hq,hd,cube_rows hq hd,read_contact hw hz hu hq hd⟩

end J2.TwentyFour396
