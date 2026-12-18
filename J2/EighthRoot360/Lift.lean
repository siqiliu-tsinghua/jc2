module

public import J2.EighthRoot360.Input
public import J2.TwelveOrbit.Lift

/-! # Extending the weighted eighth root through order seven -/

@[expose] public section
noncomputable section
namespace J2.EighthRoot360
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}
open Approx
open TwelveOrbit (weight level)

namespace Input
variable (h : Input P Q R f J a b) {d : K}
include h

omit [CharZero K] [IsAlgClosed K] in
theorem start (d : K) : Starts ((balanced 2 d)^8 * P) (8*11) := by
  have hs : Starts ((balanced 2 d)^8) 40 := by
    constructor
    · rw [map_pow,border_balanced]; simp
    · rw [map_pow,border_balanced,← pow_mul,natTrailingDegree_X_pow]
  have hp : Starts P 48 := by
    refine ⟨h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero),?_⟩
    rw [← row_order_zero,h.first,order_pow h.monic.ne_zero,h.root]
  exact hs.mul hp

theorem weighted (d : K) :
    Bound (inward ↑(7:ℕ) ↑(11:ℕ)) ((balanced 2 d)^8 * P) (-((↑(7:ℕ):ℤ)*↑(8*11:ℕ))) :=
  (((weight d).pow 8).mul h.split.choose_spec.choose_spec.1.first).mono (by decide)

theorem light (hz : z ≠ 0) (ho : f.rootMultiplicity z = 2)
    (hr : PowerRow 8 ((balanced 2 d)^8 * P) i g) (hi : i < 8) : 7 ≤ g.rootMultiplicity z := by
  have hp : Starts (center z P) (8*1) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,ho])
  have hw : (border ((balanced 2 d)^8)).eval z ≠ 0 := by
    rw [map_pow,border_balanced,eval_pow,eval_pow,eval_X]
    exact pow_ne_zero _ (pow_ne_zero _ hz)
  obtain ⟨U,path,hs,hb⟩ := GD.light_lower (E := 32) (F := 40) (c := 3) hp
    (by decide) (by decide) (h.centered z) h.jn (by decide +kernel)
  have := hr.order_unit (by decide) (by decide) path hs hb (by decide) hw
  omega

theorem lift (hl : Level (dir 1 1) P 64) (d : K) :
    ∃ S, border S = X^11*(X-C a)*(X-C b) ∧ Level (dir 1 1) S 13 ∧
      x K^8 ∣ (balanced 2 d)^8*P-S^8 := by
  have hm := ((monic_X_pow 11).mul (monic_X_sub_C a)).mul (monic_X_sub_C b)
  have hd : (X^11*(X-C a)*(X-C b)).natDegree = 13 := by
    rw [((monic_X_pow 11).mul (monic_X_sub_C a)).natDegree_mul (monic_X_sub_C b),
      (monic_X_pow 11).natDegree_mul (monic_X_sub_C a)]
    simp
  refine Approx.lift (by decide) hm.ne_zero hd ?_ ((((level d).pow 8).mul hl).mono (by decide)) ?_
  · rw [map_mul,map_pow,border_balanced,h.eighth,← mul_pow,← mul_assoc,← mul_assoc,← pow_add]
  intro i g hi hr _
  have ht := hr.order_zero (by decide) (by decide) (h.start d) (h.weighted d) (by decide)
  rw [mul_pow,mul_pow,← pow_mul]
  exact three_dvd hr.nz h.left_ne h.right_ne h.sep (by rw [row_order_zero]; omega)
    (h.light h.left_ne h.one hr hi) (h.light h.right_ne h.two hr hi)

end Input

end J2.EighthRoot360
