module

public import J2.Good.Horner
public import J2.SevenPair.Leading

/-! # Reducing a root of the angular equation at a place over 71 -/

@[expose] public section
noncomputable section
namespace J2.SevenPair.Reduction
open Check.Horner Good IsLocalRing Angle

variable {K : Type*} [Field K] {X : K}

theorem at_angle (A : ValuationSubring K) [CharP (ResidueField A) 71] (h : val X phi = 0) :
    ∃ x, Red A X x ∧ val x phi = 0 := by
  apply reduce_root h
  have he : val (0:ZMod 71) phi.reverse ≠ 0 := by decide +kernel
  let : _root_.Fact (Nat.Prime 71) := ⟨by decide⟩
  let g := ZMod.castHom (dvd_refl 71) (ResidueField A)
  have hn := (map_ne_zero_iff g g.injective).mpr he
  rwa [map_val,map_zero] at hn

end J2.SevenPair.Reduction
