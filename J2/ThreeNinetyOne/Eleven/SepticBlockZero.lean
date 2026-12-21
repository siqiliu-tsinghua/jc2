module

public import J2.ThreeNinetyOne.Eleven.SepticBlockRead

/-! # The common vanishing rows and the first pivot -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed Check.LinearMod

namespace Block

variable {Y : ResidueField O} {δ ρ : K} {x : ℕ → ResidueField O}

theorem pivot (w : ℕ → K) : image w 63 = 3*w 0 := by
  have ht : ∀ j : Fin 61, packed matrix 63 j = if j.val = 0 then 3 else 0 := by
    decide +kernel
  rw [image,action,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by decide : 0 < 61))]
  · rw [show packed matrix 63 0 = 3 from ht ⟨0,by decide⟩,Int.cast_ofNat]
  intro j hj hn
  have he : packed matrix 63 j = if j = 0 then 3 else 0 := ht ⟨j,Finset.mem_range.mp hj⟩
  rw [he,ite_eq_right hn,Int.cast_zero,zero_mul]

variable [CharZero K] [CharP (ResidueField O) 7]
    (y : Deep O h p q v z c e Y) (hr : Scaled O h p q v z c ρ b d x)
    (hc : Series.Control O (point p q v z ρ) Y)

include y hr hc

theorem vanish (hi : i < 68) : image x i = 0 := by
  by_cases h₀ : i < 58
  · have ht := read y hr hc (by omega : i < 104)
    by_cases hi' : i = 57
    · subst i
      have hz : Red O (p*(d*source h.coeff p v z 0)) 0 := by
        simpa only [mul_zero] using y.small.mul (origin y hr)
      apply ht.eq hz
      change d*(p*source h.coeff p v z 0) = p*(d*source h.coeff p v z 0)
      ring
    refine ht.eq (Red.zero O) ?_
    unfold equations
    split
    · rw [pow4_eq,y.sys.fourth _ (by omega) (by omega),mul_zero]
    split
    · unfold adjust
      dsimp only
      rw [pow4_eq,conv_eq,← pow_succ]
      split
      · rw [y.sys.fifth _ (by omega) (by omega),mul_zero]
      rw [y.sys.fifth _ (by omega) (by omega),y.sys.fifth _ (by omega) (by omega)]
      ring
    split
    · rw [mul_zero]
    rw [ite_eq_left (show i = 56 by omega),Nat.cast_one,y.sys.mean,mul_zero]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h₀)
  refine (left_red y hr hc (show j < 16 by omega)).eq (Red.zero O) ?_
  rw [y.sys.two _ (by omega),shift,ite_eq_right (show j ≠ 13 by omega)]
  simp

theorem top : x 0 = 0 := by
  have ht := vanish y hr hc (by decide : 63 < 68)
  rw [pivot] at ht
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  linear_combination (x 0)*h₇ - 2*ht

theorem mid : x 6 = 0 := by
  have hs : Red O (d*(7*p^7)) (x 0) := hr 0 (by decide)
  rw [top y hr hc] at hs
  have hm : Red O (d*(7*q)) (x 6) := hr 6 (by decide)
  simpa only [zero_mul] using hm.eq (hs.mul y.middle) (by have := y.pn; field_simp)

theorem fourth (he : ρ^2 = (7*p^5*b)^2) : x 4 = 0 := by
  have hs : Red O (d*(7*p^7)) (x 0) := hr 0 (by decide)
  rw [top y hr hc] at hs
  have ht : Red O (d*(7*p^5*b^2)) (x 5) := hr 5 (by decide)
  have hm : Red O (d*(p*ρ)) (x 4) := hr 4 (by decide)
  have hz := (hm.pow 2).eq (hs.mul ht) (by rw [mul_pow,mul_pow,he]; ring)
  simpa only [zero_mul,sq_eq_zero_iff] using hz

end Block

end Septic

end J2.ThreeNinetyOne.Eleven
