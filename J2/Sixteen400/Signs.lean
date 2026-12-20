module

public import J2.Sixteen400.Reduction

/-! # An obstruction independent of the signs of the three residues -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial GD Opposite Good IsLocalRing
open scoped Classical

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable {x e t r : K} {O : ValuationSubring K}

def relation {K : Type*} [CommRing K] (a b c : K) :=
  ((1-a-b-c)^2-4*(a*b+a*c+b*c))^2-64*a*b*c

theorem signed (h : a+b+c = -1) : relation (a^2) (b^2) (c^2) = 0 := by
  have hr : (((a+b+c)^2-a^2-b^2-c^2)^2-4*(a^2*b^2+a^2*c^2+b^2*c^2)) =
      8*a*b*c*(a+b+c) := by ring
  rw [h] at hr
  norm_num at hr
  rw [relation,hr]
  ring

theorem no_signs [CharP (ResidueField O) 199] (h : a+b+c = -1)
    (ha : Red O (a^2) 140) (hb : Red O (b^2) 144) (hc : Red O (c^2) 40) : False := by
  have hr : Red O (relation (a^2) (b^2) (c^2)) (relation 140 144 40) :=
    ((((((Red.one O).sub ha).sub hb).sub hc).pow 2).sub ((Red.ofNat O 4).mul
      (((ha.mul hb).add (ha.mul hc)).add (hb.mul hc)))).pow 2 |>.sub
        ((((Red.ofNat O 64).mul ha).mul hb).mul hc)
  let φ := ZMod.castHom (dvd_refl 199) (ResidueField O)
  have ht : relation (140:ResidueField O) 144 40 = 73 := by
    simpa only [relation,map_add,map_sub,map_pow,map_mul,map_one,map_ofNat] using
      congrArg φ (by unfold relation; decide +kernel : relation (140:ZMod 199) 144 40 = 73)
  rw [ht] at hr
  have hn : (73:ResidueField O) ≠ 0 := by
    simpa using FiveRows.nonzero_nat (K := ResidueField O) (n := 73) (by decide)
  exact hn (hr.of_eq_zero (signed h))

end J2.Sixteen400
