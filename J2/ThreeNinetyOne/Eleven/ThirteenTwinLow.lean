module

public import J2.ThreeNinetyOne.Eleven.ThirteenResonance
public import J2.ThreeNinetyOne.Eleven.ThirteenCenter

/-! # The low coefficient of the first response after division by the root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic
namespace Twin

/-- Coefficient at offset three after dividing a series by the root. -/
def thirdSlot (x : K) (g : ℕ → K) :=
  g 3 - 5*g 2 + (25-x)*g 1

def takeRow (h g : ℕ → K) :=
  thirdSlot (h 2) g + (10*h 2 - h 3 - 125)*g 0

def factor₂ {R : Type*} [CommRing R] (v z p q : R) :=
  2*p*v - 2*q - 2*v^3 - 3*v^2 - 3*v*z - 3*z

def rest₂ {R : Type*} [CommRing R] (v z p q r s : R) :=
  891590832*p^2*v - 2029134040*p^2 + 271969256*p*q - 3489756160*p*v^3 + 21837972160*p*v^2 +
    603474*p*v*z - 59891170400*p*v - 1111740*p*z + 63223713000*p - 2197717440*q*v^2 +
    7584040160*q*v + 127994*q*z - 8946553800*q - 717687136*r*v + 1069537320*r - 97662440*s +
    1649162240*v^5 - 13356851200*v^4 - 1216914*v^3*z + 75838400000*v^3 + 4616229*v^2*z -
    256476552000*v^2 + 189*v*z^2 - 11740000*v*z + 480052695000*v - 171*z^2 + 12144500*z -
    384016250000

set_option maxHeartbeats 3200000 in
theorem low (x : ℕ → K) (h₀ : x 0 = 1) (h₁ : x 1 = 5) :
    takeRow x (fun i => low2 x 1 v z (2+i)) +
      5 * Center.core (meanAux x 1 v 6) 1 z =
    z*factor₂ v z (x 2) (x 3) + 7*rest₂ v z (x 2) (x 3) (x 4) (x 5) := by
  norm_num [takeRow,thirdSlot,low2,peel,force2,move,back,Center.core,meanAux,acc,
    h₀,h₁,factor₂,rest₂]
  ring

theorem map_rest₂ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (v z p q r s : R) :
    φ (rest₂ v z p q r s) = rest₂ (φ v) (φ z) (φ p) (φ q) (φ r) (φ s) := by
  simp only [rest₂,map_mul,map_add,map_sub,map_pow,map_ofNat]

theorem remainder {r s : K} {R S : ResidueField O}
    (hv : Red O v V) (hz : Red O z Z) (hp : Red O p A) (hq : Red O q B)
    (hr : Red O r R) (hs : Red O s S) :
    Red O (rest₂ v z p q r s) (rest₂ V Z A B R S) := by
  obtain ⟨v,rfl,rfl⟩ := hv
  obtain ⟨z,rfl,rfl⟩ := hz
  obtain ⟨p,rfl,rfl⟩ := hp
  obtain ⟨q,rfl,rfl⟩ := hq
  obtain ⟨r,rfl,rfl⟩ := hr
  obtain ⟨s,rfl,rfl⟩ := hs
  exact ⟨rest₂ v z p q r s, map_rest₂ O.subtype v z p q r s, map_rest₂ (residue O) v z p q r s⟩

theorem map_factor₂ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (v z p q : R) :
    φ (factor₂ v z p q) = factor₂ (φ v) (φ z) (φ p) (φ q) := by
  simp only [factor₂,map_mul,map_sub,map_pow,map_ofNat]

theorem leading [CharP (ResidueField O) 7]
    (hv : Red O v 1) (hz : Red O z 0) (hp : Red O p 3) (hq : Red O q 3) :
    Red O (factor₂ v z p q) 2 := by
  have hu : Red O (factor₂ v z p q) (factor₂ (1:ResidueField O) 0 3 3) := by
    have aux {V Z A B : ResidueField O}
        (hv : Red O v V) (hz : Red O z Z) (hp : Red O p A) (hq : Red O q B) :
        Red O (factor₂ v z p q) (factor₂ V Z A B) := by
      obtain ⟨v,rfl,rfl⟩ := hv
      obtain ⟨z,rfl,rfl⟩ := hz
      obtain ⟨p,rfl,rfl⟩ := hp
      obtain ⟨q,rfl,rfl⟩ := hq
      exact ⟨factor₂ v z p q, map_factor₂ O.subtype v z p q, map_factor₂ (residue O) v z p q⟩
    exact aux hv hz hp hq
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  rwa [show factor₂ (1:ResidueField O) 0 3 3 = 2 by
    unfold factor₂; linear_combination -h₇] at hu

end Twin

end Thirteen

end J2.ThreeNinetyOne.Eleven
