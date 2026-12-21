module

public import J2.ThreeNinetyOne.Eleven.SepticProjection

/-! # Vanishing of the three higher reference coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Joint

variable {T : ResidueField O}

private theorem red_cubic (hp : Red O p 0) (hv : Red O v 0) (hz : Red O z 0)
    (a b c r s t : ℕ) :
    Red O (a*p^3+b*p^2*v+c*p*v^2+r*p*z+s*v^3+t*v*z) 0 := by
  simpa only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] using
    ((((((Red.nat O a).mul (hp.pow 3)).add (((Red.nat O b).mul (hp.pow 2)).mul hv)).add
      (((Red.nat O c).mul hp).mul (hv.pow 2))).add (((Red.nat O r).mul hp).mul hz)).add
      ((Red.nat O s).mul (hv.pow 3))).add (((Red.nat O t).mul hv).mul hz)

set_option maxHeartbeats 600000 in
/-- Exact identities over the original field. All correction terms contain
seven and a small factor, so they disappear after the common rescaling. -/
theorem fourth_order (hp : Red O p 0) (hv : Red O v 0) (hz : Red O z 0)
    (h₇ : Red O (d*7) T)
    (h₀ : Red O (d*lead2 p v z 0) A) (h₁ : Red O (d*lead2 p v z 1) B)
    (h₂ : Red O (d*lead3 p v z 0) D) :
    Red O (d*lead2 p v z 2) 0 ∧ Red O (d*lead3 p v z 1) 0 ∧
    Red O (d*lead3 p v z 2) 0 := by
  have ha : Red O (d*(p*p*z)) 0 := by
    have he := ((((Red.nat O 3).mul (hp.pow 2)).mul h₀).add
      ((hp.add ((Red.nat O 3).mul hv)).mul h₁)).add (hp.mul h₂)
    have hf := he.sub ((h₇.mul hp).mul (red_cubic hp hv hz 1 3 6 3 3 3))
    simp [lead2,lead3] at hf
    convert hf using 1
    ring
  have hb : Red O (d*(p*v*z)) 0 := by
    have he := (((((Red.nat O 2).mul (hp.pow 2)).add
      (((Red.nat O 5).mul hp).mul hv)).mul h₀).add
      ((((Red.nat O 2).mul hp).add ((Red.nat O 5).mul hv)).mul h₁)).add
      (((Red.nat O 2).mul hp).mul h₂)
    have hf := he.sub ((h₇.mul hp).mul (red_cubic hp hv hz 2 4 11 4 8 8))
    simp [lead2,lead3] at hf
    convert hf using 1
    ring
  refine ⟨ha,?_,?_⟩
  · have he := ((Red.nat O 5).mul ha).add ((Red.nat O 4).mul hb)
    simp only [mul_zero,add_zero] at he
    convert he using 1
    simp only [lead3]
    ring
  have he := ((Red.nat O 5).mul ha).mul hv
  simp only [mul_zero] at he
  convert he using 1
  simp only [lead3]
  ring

end Joint

end Septic

end J2.ThreeNinetyOne.Eleven
