module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenMixed

/-! # The common term at weight nine and its exact elimination at weight twelve -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Seven

/-- Consequences over the residue field of the scaled mixed equations. -/
structure Residual (ξ : Point K) (r u v z : K) : Prop where
  t : ξ.t = 0
  rise_eq : coeffs ξ rise = 0
  j : ξ.j = r*jValue u v z
  k : ξ.k = r*kValue u v z
  sqA : Form.squareA.value ξ r u v z = 0
  sqB : Form.squareB.value ξ r u v z = 0
  first : ξ.s*r*Form.first.alpha u v z = 0
  second : ξ.s*r*Form.second.alpha u v z = 0
  cross : Form.first.value ξ r u v z * Form.second.alpha u v z =
    Form.second.value ξ r u v z * Form.first.alpha u v z

variable {δ : K} {x : ℕ → ResidueField O} [CharP (ResidueField O) 7] [CharZero K]
    (y : Window O h u v 1 z a b U V 1 Z)
    (hs : Scaled O h (point h) a⁻¹ b⁻¹ δ x) {l' : Form} (ha : a ≠ 0) (hb : b ≠ 0)

include y hs hb in
omit [CharZero K] in
theorem corner (hi : i < 9) :
    Red O (δ^6*high3 h.coeff i) (x 51*small3 (shape (ResidueField O)) U V 1 Z i) := by
  have he := hs.other.mul (y.read3 (by omega : i < 15))
  rw [sub_eq_zero.mp (y.link.three i hi),mul_assoc,inv_mul_cancel_left₀ hb] at he
  exact he

include y hs ha hb in
theorem initial_product (hl : l'.Verified) (hw : l'.w = 6) :
    (tuple x).s*x 51*l'.alpha U V Z = 0 := by
  have he := hs.control.lower (mixed y hs ha hb hl) (by omega : 9 < l'.w+6)
  exact ((hs.control.s.mul hs.other).mul (l'.red y.rp y.rq y.rz)).eq he
    (by rw [show (9:ℕ) = 3+6 from rfl,pow_add]; ring)

include y hs in
theorem reduce (ho : Off U V Z) : Residual (tuple x) (x 51) U V Z ∧
    x 0 = 0 ∧ x 1 = 0 ∧ ∀ i, 7 ≤ i → i < 49 → x i = 0 := by
  obtain ⟨hn,hm⟩ := poles y ho
  have ha : a ≠ 0 := fun h => hn (h ▸ O.zero_mem)
  have hb : b ≠ 0 := fun h => hm (h ▸ O.zero_mem)
  obtain ⟨h₀,h₁,ht,hs',hr⟩ := upper y ha hs ho.pair
  have hj := corner y hs hb (by decide : 0 < 9)
  have hk := corner y hs hb (by decide : 2 < 9)
  rw [jvalue] at hj
  rw [kvalue] at hk
  refine ⟨⟨ht,hs',hs.control.j.eq hj rfl,hs.control.k.eq hk rfl,?_,?_,
    initial_product y hs ha hb Form.first_verified rfl,
    initial_product y hs ha hb Form.second_verified rfl,?_⟩,h₀,h₁,hr⟩
  · exact (mixed y hs ha hb Form.squareA_verified).eq (Red.zero _) (by
      simp [Form.alpha,mix,Form.squareA])
  · exact (mixed y hs ha hb Form.squareB_verified).eq (Red.zero _) (by
      simp [Form.alpha,mix,Form.squareB])
  exact ((mixed y hs ha hb Form.first_verified).mul (Form.second.red y.rp y.rq y.rz)).eq
    ((mixed y hs ha hb Form.second_verified).mul (Form.first.red y.rp y.rq y.rz))
    (by rw [show Form.first.w = Form.second.w from rfl]; ring)

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
