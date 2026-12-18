module

public import J2.GD.Flux.Next
public import J2.GD.Flux.Cancel
public import J2.Twenty345.Input

/-! # The inverse-root equation at the third row with stationary linear row -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.ThirdRow
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f F p W L : K[X]}
  {a b z J s α A : K} {P Q R : Plane K} {i j k n : ℕ}
variable {S : Plane K} {t : ℕ}

private theorem third (h : InverseJet 10 t 2 25 P S f) (hf : f ≠ 0)
    (hp : coeffX P 1 = 0) : 10*f^2*coeffX S 3 + f^t*coeffX P 3 = 0 := by
  have hd : x K^25 ∣ (10:Plane K)*(P*J2.radial 0 S)+S*J2.radial 0 P := by
    convert (h.along_x hf).neg_right using 1
    simp only [J2.radial,Int.cast_zero,Nat.cast_ofNat]
    ring
  have hs := h.first hf (by decide)
  rw [hp,mul_zero,add_zero] at hs
  have h₁ : coeffX S 1 = 0 := (mul_eq_zero.mp hs).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hf))
  have hh := coeffX_vanish hd (by decide : 3 < 25)
  rw [coeffX_add,← Nat.cast_ofNat (R := Plane K) (n := 10),coeffX_nat,coeffX_mul,coeffX_mul] at hh
  norm_num [Finset.sum_range_succ,coeffX_radial,h.origin,h.base,h₁,hp] at hh
  apply mul_left_cancel₀ (by norm_num : (3:K[X]) ≠ 0)
  linear_combination -hh

open Poles in
theorem raw (h : Input P Q R f J) (hp : coeffX P 1 = 0) :
    ∃ (t : ℕ) (W : K[X]), 2 ≤ t ∧
      10*f^2*(10*f*derivative W - ((t:K[X])*10+2)*derivative f*W) =
      9*C J*f^(t+1)*coeffX P 3 := by
  obtain ⟨t,S,ht,hi⟩ := inverseJet (by decide : 0 < 10) h.first 24
  have hn : InverseJet 10 t 2 25 P S f := hi
  obtain ⟨W,hw⟩ := hn.extract_shift (d := 1) (F := 15) h.monic.ne_zero
    (by decide : 21+3 < 25) (by decide) Q
  have hj : localJac (↑(1*10:ℕ)) (↑(15:ℕ)) P Q = MvPolynomial.C J*x K^21 := h.equation
  rw [hj,mul_left_comm S,mul_comm S (x K^21),← vertical_C,coeffX_vertical_mul,coeffX_pad] at hw
  norm_num at hw
  refine ⟨t,W,ht,?_⟩
  rw [pow_succ]
  linear_combination -10*f^2*hw - 9*C J*f*(third hn h.monic.ne_zero hp)

end J2.Twenty345.ThirdRow
