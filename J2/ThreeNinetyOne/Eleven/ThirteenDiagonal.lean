module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenExtraRead
public import J2.ThreeNinetyOne.Eleven.ThirteenSevenOnly

/-! # Degree thirteen forces the two residual velocities to agree -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Seven

variable {δ : K} {x : ℕ → ResidueField O} [CharP (ResidueField O) 7] [CharZero K]
    (y : Window O h u v 1 z a b U V 1 Z)
    (hs : Scaled O h (point h) a⁻¹ b⁻¹ δ x)

include y hs

theorem corrected (ha : a ≠ 0) : coeffs (tuple x) Last.result = 0 := by
  let fr := hs.inner (by decide : 18 < 21)
  have hh := compact_root y hs (by decide : 18 < 21) fr
  obtain ⟨f,g,c,e,w⟩ := y.origin
  have ht := Last.last_row hs.control.nz hs.control.small w hh
  have hc : Tracks fr (input Last.correction (lit 0)) (coeffs (point h) Last.correction) :=
    fixed fr rfl
  have hy := ((rules fr).far2 hh 7 (by decide)).add
    ((num fr 2).mul ((rules fr).far2 hh 0 (by decide)))
  have hx := Last.refresh hs.control.nz hs.control.small hy Last.y_part
  have he := reported hs.control (ht.sub (hc.mul hx)) Last.cubic
  have hz (i : ℕ) (hi : i < 10) : Red O (δ^18*high2 h.coeff i) 0 := by
    simpa only [zero_mul] using high_pair y ha
      (hs.control.lower hs.pole (by decide : 18 < 21)) hi
  have hp := ((center fr Last.correction).mul ((hz 7 (by decide)).add
    ((Red.ofNat O 2).mul (hz 0 (by decide))))).neg
  simp only [mul_zero,zero_add,neg_zero] at hp
  exact he.eq hp (by push_cast; ring)

theorem impossible (ho : Off U V Z) : False := by
  obtain ⟨hs',ht,ha,hb,hj,hk,hc⟩ := only_c y hs ho
  have he := corrected y hs (fun he => (poles y ho).1 (he ▸ O.zero_mem))
  norm_num [Last.result,coeffs,Point.value,hs',ht,hj,hk] at he
  exact hc (he.resolve_left (char_ne 6 (by decide)))

end Seven

theorem Setup.not_off [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (w : Setup O f g h u v z c e U V Z) (ho : Seven.Off U V Z) : False := by
  have y := Seven.original w ho.active
  obtain ⟨ha,hb⟩ := Seven.poles y ho
  obtain ⟨δ,x,hs⟩ := Seven.scale y.root (Seven.point_small y) (Red.reciprocal ha) (Red.reciprocal hb)
  exact Seven.impossible y hs ho

theorem Setup.diagonal [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (w : Setup O f g h u v z c e U V Z) : U ≠ 0 ∧ U = V ∧ Z = 0 := by
  rcases w.directions with ho|hd|ho
  · exact (w.not_off (.inl ho)).elim
  · exact hd
  exact (w.not_off (.inr ho)).elim

end Thirteen

end J2.ThreeNinetyOne.Eleven
