module

public import J2.Fourteen23.Center
public import J2.Quintic.Shift

/-! # Early zeros and precise positions on the terminal chart -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue ThreeSixes TwoRows CommonRow Cluster Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

abbrev angP (P : Plane K) := focus 2 3 28 P
abbrev angQ (Q : Plane K) := focus 2 3 42 Q

namespace Centered
variable (h : Centered P Q R f J)
include h

theorem product (j : ℕ) : zoom 2 3 (y K^j*Q) = x K^(2*j+84)*(vertical (X^j)*angQ Q) := by
  have he := zoom_eq (m := 84) h.tied.second
  change zoom 2 3 Q = x K^84*angQ Q at he
  rw [map_mul,map_pow,map_pow,vertical_X,he,pow_add,pow_mul]
  rw [show zoom 2 3 (y K) = x K^2*y K by simp [zoom],mul_pow]
  ring

theorem early (ht : Mark P (y K^j*Q) 40 g) (hj : j ≤ 2) : X^(10+j) ∣ g := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  by_contra hn
  have := (h.value ht (by omega)).zoom_min hn (by decide) (by decide : 0 < 2)
    (by decide : 0 < 3) h.tied.first (Dvd.intro _ (h.product j).symm) (by omega)
  omega

theorem next (ht : Mark P (y K^j*Q) 40 g) (hi : i ≤ 14)
    (he : k+2*j+84 = 3*i+54) :
    AtIndex (angP P) (vertical (X^j)*angQ Q) 28 3 k (g.coeff i) :=
  (h.value ht hi).zoom_to (M := 3) (by decide) (by decide : 0 < 2) (by decide : 0 < 3)
    h.tied.first (h.product j) (by omega) (by omega)

theorem base (ht : Mark P Q 40 g) : g.coeff 10 ≠ 0 := by
  intro hz
  apply h.heavy.probe (G := 1) (w := 0) (n := 5) (i := 10) _ (by decide) (by decide) rfl rfl
  · rw [one_mul]
    obtain ⟨W,hw,he⟩ := TwoRows.piece ht h.full.table.monic 256
    exact ⟨_,W,hw,by rwa [← he,slice_coeff] at hz⟩
  rw [map_one]
  have hy := MomentLead.y K 2 3
  simpa using (show MomentLead 2 3 (0*1) (y K^0) from
    ⟨hy.1.inward_power 0,by rw [hy.1.initial_power,hy.2,pow_zero,zero_mul,pow_zero]⟩)

end Centered

end J2.Fourteen23
