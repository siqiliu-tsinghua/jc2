module

public import J2.TwelveOrbit.Input
public import J2.Approx.Reverse
public import J2.Approx.PartnerOrder
public import J2.Residue.CarryPowers

/-! # Lifting the weighted sixth root through order seven -/

@[expose] public section
noncomputable section
namespace J2.TwelveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

open Approx

omit [CharZero K] [IsAlgClosed K] in
theorem weight (d : K) :
    Bound (inward ↑(7:ℕ) ↑(11:ℕ)) (balanced 2 d) (-((↑(7:ℕ):ℤ)*↑(5:ℕ))) :=
  ((((bound_y _ _).mul ((bound_y _ _).sub
    (((bound_x _ _).C_mul d).mono (by decide : inward 7 11 0 ≤ inward 7 11 1)))).pow 2).mul
    (bound_y _ _)).mono (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem level (d : K) : Level (dir 1 1) (balanced 2 d) 5 :=
  ((((bound_y _ _).mul ((bound_y _ _).sub
    (((bound_x _ _).C_mul d).mono (by decide : dir 1 1 0 ≤ dir 1 1 1)))).pow 2).mul
    (bound_y _ _)).mono (by decide)

namespace Input
variable (h : Input P Q R f J a b) {d : K}
include h

omit [CharZero K] [IsAlgClosed K] in
theorem start (d : K) : Starts ((balanced 2 d)^6 * P) (6*11) := by
  have hs : Starts ((balanced 2 d)^6) 30 := by
    constructor
    · rw [map_pow,border_balanced]; simp
    · rw [map_pow,border_balanced,← pow_mul,natTrailingDegree_X_pow]
  have hp : Starts P 36 := by
    refine ⟨h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero),?_⟩
    rw [← row_order_zero,h.first,order_pow h.monic.ne_zero,h.root]
  exact hs.mul hp

theorem weighted (d : K) :
    Bound (inward ↑(7:ℕ) ↑(11:ℕ)) ((balanced 2 d)^6 * P) (-((↑(7:ℕ):ℤ)*↑(6*11:ℕ))) :=
  (((weight d).pow 6).mul h.split.choose_spec.choose_spec.1.first).mono (by decide)

theorem light (hz : z ≠ 0) (ho : f.rootMultiplicity z = 2)
    (hr : PowerRow 6 ((balanced 2 d)^6 * P) i g) (hi : i < 8) : 5 ≤ g.rootMultiplicity z := by
  have hp : Starts (center z P) (6*1) := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,ho])
  have hq : Starts (center z Q) 8 := row_center_starts
    (h.second.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.second,order_pow h.monic.ne_zero,ho])
  have hw : (border ((balanced 2 d)^6)).eval z ≠ 0 := by
    rw [map_pow,border_balanced,eval_pow,eval_pow,eval_X]
    exact pow_ne_zero _ (pow_ne_zero _ hz)
  have hj : localJac 32 24 (center z Q) (center z P) = MvPolynomial.C (-J)*x K^53 := by
    rw [localJac_swap,map_neg,neg_mul]
    exact congrArg Neg.neg (h.centered z)
  have ht := hr.order_partner (a := 4) (c := 3) (E := 32) (F := 24)
    (by decide) (by decide) hw hp hq hj (neg_ne_zero.mpr h.jn) rfl rfl
    (by decide) (by decide) (by decide +kernel)
  omega

theorem lift (hl : Level (dir 1 1) P 48) (d : K) :
    ∃ S, border S = X^11*(X-C a)*(X-C b) ∧ Level (dir 1 1) S 13 ∧
      x K^8 ∣ (balanced 2 d)^6*P-S^6 := by
  have hm := ((monic_X_pow 11).mul (monic_X_sub_C a)).mul (monic_X_sub_C b)
  have hd : (X^11*(X-C a)*(X-C b)).natDegree = 13 := by
    rw [((monic_X_pow 11).mul (monic_X_sub_C a)).natDegree_mul (monic_X_sub_C b),
      (monic_X_pow 11).natDegree_mul (monic_X_sub_C a)]
    simp
  refine Approx.lift (by decide) hm.ne_zero hd ?_ ((((level d).pow 6).mul hl).mono (by decide)) ?_
  · rw [map_mul,map_pow,border_balanced,h.sixth,← mul_pow,← mul_assoc,← mul_assoc,← pow_add]
  intro i g hi hr _
  have ht := hr.order_zero (by decide) (by decide) (h.start d) (h.weighted d) (by decide)
  rw [mul_pow,mul_pow,← pow_mul]
  exact three_dvd hr.nz h.left_ne h.right_ne h.sep (by rw [row_order_zero]; omega)
    (h.light h.left_ne h.one hr hi) (h.light h.right_ne h.two hr hi)

end Input

end J2.TwelveOrbit
