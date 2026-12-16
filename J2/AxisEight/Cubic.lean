module

public import J2.AxisEight.Reverse

/-! # Recovering the cubic root in the three transported rows -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] [CharZero K] {P Q U V : Plane K} {J j h a b c d e : K}
    {A B F G H I M N T R W L : K[X]} {k i n m : ℕ}
    {f g r t φ ψ : K[X]} {q : ℕ}
open GD
local notation "D" => GD.radial

omit [CharZero K] in
theorem Window.square (h : Window A B F G H I M N j) :
    Agree 18 (3*reflect 24 A*reflect 26 H) (reflect 25 F^2) := by
  have hl := mirror_order (show (3*A*H-F^2).natDegree+18 ≤ 24+26 from
    Nat.add_le_add_right h.second _)
  rw [mul_assoc,pow_two,reflect_sub,← Nat.cast_ofNat (R := Polynomial K) (n := 3),
    mirror_nat,reflect_mul _ _ h.da.le h.dh,reflect_mul _ _ h.df.le h.df.le,Nat.cast_ofNat,
    ← mul_assoc,← pow_two] at hl
  exact hl

omit [CharZero K] in
theorem Window.cube (h : Window A B F G H I M N j) :
    Agree 18 (27*(reflect 24 A)^2*reflect 27 M-9*reflect 24 A*reflect 25 F*reflect 26 H+
      2*(reflect 25 F)^3) 0 := by
  have hl := mirror_order (show (27*A^2*M-9*A*F*H+2*F^3).natDegree+18 ≤ 24+24+27 by
    have := h.third
    omega)
  rw [show 27*A^2*M-9*A*F*H+2*F^3 = 27*(A*A*M)-9*(A*F*H)+2*(F*F*F) by ring,
    reflect_add,reflect_sub,← Nat.cast_ofNat (R := Polynomial K) (n := 27),
    ← Nat.cast_ofNat (R := Polynomial K) (n := 9),← Nat.cast_ofNat (R := Polynomial K) (n := 2),
    mirror_nat,mirror_nat,mirror_nat,
    reflect_mul _ _ (natDegree_mul_le.trans (add_le_add h.da.le h.da.le)) h.dm,
    reflect_mul _ _ (natDegree_mul_le.trans (add_le_add h.da.le h.df.le)) h.dh,
    reflect_mul _ _ (natDegree_mul_le.trans (add_le_add h.df.le h.df.le)) h.df.le,
    reflect_mul _ _ h.da.le h.da.le,reflect_mul _ _ h.da.le h.df.le,
    reflect_mul _ _ h.df.le h.df.le] at hl
  unfold Agree
  rw [sub_zero]
  push_cast at hl
  convert hl using 1
  ring

variable {U : Polynomial K}

theorem root_rows (hφ : φ.eval 0 ≠ 0) (hf : Agree q f (φ^3))
    (hF : Agree q F (3*φ^2*U))
    (h₂ : Agree q (3*f*H) (F^2))
    (h₃ : Agree q (27*f^2*M-9*f*F*H+2*F^3) 0) :
    Agree q H (3*φ*U^2) ∧ Agree q M (U^3) := by
  have hh : Agree q H (3*φ*U^2) := by
    apply cancel_jet (f := 3*φ^3) (by simp [hφ])
    have hp := (((Agree.refl 3).mul hf).mul (Agree.refl H)).symm.trans
      (h₂.trans (hF.pow 2))
    convert hp using 1
    ring1
  refine ⟨hh,?_⟩
  have hu := hF.mul hh
  have he := ((((Agree.refl 27).mul (hf.pow 2)).mul (Agree.refl M)).sub
    (((Agree.refl 9).mul hf).mul hu)).add ((Agree.refl 2).mul (hF.pow 3))
  rw [← mul_assoc] at he
  have hl := he.symm.trans h₃
  apply cancel_jet (f := 27*φ^6) (by simp [hφ])
  unfold Agree at hl ⊢
  convert hl using 1
  ring1
def flow3 (r φ : K[X]) := op r 1 2 (op r 1 1 (op r 1 0 φ))

theorem Window.flow (h : Window A B F G H I M N j)
    (hr : R.natDegree ≤ 2) (he : F = act R 3 A)
    (hφ : φ.eval 0 ≠ 0) (hf : Agree 18 (reflect 24 A) (φ^3)) :
    Agree 18 (reflect 27 (thrice R 1 F H M)) (3*φ^2*flow3 (reflect 2 R) φ) := by
  have hw := act_degree hr h.df.le (by decide) 2
  have hF := mirror (d := 0) (m := 3) (i := 3) h.da.le hr (by decide) rfl rfl
  rw [← he] at hF
  have hv := op_congr hf (reflect 2 R) 3 0
  rw [← hF] at hv
  have hx := hv
  rw [op_first] at hx
  obtain ⟨hh,hm⟩ := root_rows hφ hf hx h.square h.cube
  rw [thrice,reflect_add,reflect_sub,← Nat.cast_ofNat (R := K[X]) (n := 3),
    mirror_nat,mirror_nat,Nat.cast_ofNat,
    mirror (m := 3) (d := 2) h.dh hr (by decide) rfl rfl,
    mirror (m := 3) (d := 2) hw hr (by decide) rfl rfl,
    mirror (m := 3) (d := 1) h.df.le hr (by decide) rfl rfl,flow3,← op_third]
  exact (((Agree.refl _).mul hm).sub ((Agree.refl _).mul (op_congr hh _ _ _))).add
    (op_congr (op_congr hv _ _ _) _ _ _)

end J2.AxisEight
