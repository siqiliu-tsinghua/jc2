module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenInterpolate

/-! # Combining the four residual equations with the original multipliers -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent
namespace Seven

def multiplier (K : Type*) [Field K] : K := 2*(31*32*33)

theorem multiplier_one [CharP (ResidueField O) 7] :
    Red O (multiplier K) 1 := by
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have he : (2*(31*32*33):ResidueField O) = 1 := by linear_combination 9353*h₇
  simpa only [he,multiplier] using (Red.ofNat O 2).mul
    (((Red.ofNat O 31).mul (Red.ofNat O 32)).mul (Red.ofNat O 33))

variable {δ : K} {x : ℕ → ResidueField O} [CharP (ResidueField O) 7] [CharZero K]
    (y : Window O h u v 1 z a b U V 1 Z)
    (hs : Scaled O h (point h) a⁻¹ b⁻¹ δ x) {l' : Form} (ha : a ≠ 0) (hb : b ≠ 0)

include y hb in
omit [CharP (ResidueField O) 7] [CharZero K] in
theorem response_eq (hi : i < 9) :
    high3 h.coeff i = b⁻¹ * (low3 h.coeff u v z (3+i)/(31*32*33)) := by
  have he := y.link.three i hi
  rw [rem3,small3,Single.divided,one_pow,sub_self,zero_mul,add_zero,sub_eq_zero] at he
  rw [he,inv_mul_cancel_left₀ hb]

include y hs ha hb

theorem linked_col (_hi : i ≤ 9) (hj : j < 21) :
    Red O (δ^j*(multiplier K*col K h.coeff i -
      b⁻¹*(2*sample K h.coeff u v z i))) 0 := by
  unfold col sample
  split
  next hk =>
    rw [response_eq y hb hk,multiplier]
    have he : 2*(31*32*33)*(b⁻¹*(low3 h.coeff u v z (3+i)/(31*32*33))) -
        b⁻¹*(2*low3 h.coeff u v z (3+i)) = 0 := by ring
    rw [he,mul_zero]
    exact Red.zero _
  have hz (k : ℕ) (hk : k < 10) : Red O (δ^j*high2 h.coeff k) 0 := by
    simpa only [zero_mul] using
      high_pair y ha (hs.control.lower hs.pole hj) hk
  have he := (multiplier_one (O:=O)).mul ((hz 7 (by decide)).add
    ((Red.ofNat O 2).mul (hz 0 (by decide))))
  simp only [mul_zero,zero_add] at he
  convert he using 1
  push_cast
  ring

theorem linked_plan {pl : Plan} (hj : j < 21) (hp : ∀ m ∈ pl, m.1 ≤ 9) :
    Red O (δ^j*(multiplier K*expression (point h) (col K h.coeff) pl -
      b⁻¹*(2*expression (point h) (sample K h.coeff u v z) pl))) 0 := by
  induction pl with
  | nil =>
    simp only [expression,mul_zero,sub_zero]
    exact Red.zero _
  | cons m l ih =>
    obtain ⟨i,t⟩ := m
    have hc := center (hs.inner hj) t
    have he := (hc.mul (linked_col y hs ha hb (i:=i) (hp (i,t) (by simp)) hj)).add
      (ih (fun m hm => hp m (List.mem_cons_of_mem _ hm)))
    rw [mul_zero,zero_add] at he
    simp only [expression]
    convert he using 1
    ring

/-- The residual preimages all use the very same product of a root coordinate
and the reciprocal of the third multiplier. -/
theorem mixed (hl : l'.Verified) :
    Red O (δ^(l'.w+6)*((point h).s*b⁻¹*l'.alpha u v z))
      (l'.value (tuple x) (x 51) U V Z) := by
  have hj : l'.w+6 < 21 := by have hw := hl.up.2.1; omega
  have he := (((multiplier_one (O:=O)).mul (read_high y hs hl)).sub
    (linked_plan y hs ha hb hj hl.up.2.2.1)).sub (hs.other.mul (read_all y hs hl))
  rw [one_mul,sub_zero] at he
  convert he using 1
  rw [pow_add]
  unfold Form.topValue Form.botValue
  ring
  rfl

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
