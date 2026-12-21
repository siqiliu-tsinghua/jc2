module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenCubic
public import J2.ThreeNinetyOne.Eleven.ThirteenSevenSquares
public import J2.ThreeNinetyOne.Eleven.ThirteenSevenLinear

/-! # Interpolating before taking the leading coefficient -/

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

theorem red_mix {r : ℕ → K} {s : ℕ → ResidueField O} (hu : Red O u U)
    (hv : Red O v V) (hz : Red O z Z) (hr : Match (Red O) 6 r s) :
    Red O (mix u v z r) (mix U V Z s) := by
  have ht := Red.ofNat O 2
  have h₀ := (((ht.mul (hu.pow 3)).sub (((Red.ofNat O 3).mul (hu.pow 2)).mul hv)).add
    (hu.mul (hv.pow 2))).sub ((ht.mul hu).mul hz)
  have h₁ := (((ht.mul (hv.pow 3)).add (((Red.ofNat O 4).mul (hu.pow 2)).mul hv)).sub
    (((Red.ofNat O 6).mul hu).mul (hv.pow 2))).sub ((ht.mul hv).mul hz)
  have h₂ := (((Red.ofNat O 4).mul (hu.pow 2)).mul hv).sub ((ht.mul hu).mul (hv.pow 2))
  have h₃ := (hu.mul (hv.pow 2)).sub ((hu.pow 2).mul hv)
  exact (((((h₀.mul (hr 0 (by decide))).add (h₁.mul (hr 1 (by decide)))).add
    (h₂.mul (hr 2 (by decide)))).add (h₃.mul (hr 3 (by decide)))).add
      (((ht.mul hu).mul hz).mul (hr 4 (by decide)))).add
        (((ht.mul hv).mul hz).mul (hr 5 (by decide)))

def Form.alpha (l : Form) (u v z : K) :=
  mix u v z (fun i => (l.lead i:K))

def Form.beta (l : Form) (ξ : Point K) (u v z : K) :=
  mix u v z (fun i => coeffs ξ (l.near i))

def Form.value (l : Form) (ξ : Point K) (r u v z : K) :=
  coeffs ξ l.far - r*l.beta ξ u v z

theorem mix_sub (u v z s d : K) (f g : ℕ → K) :
    mix u v z (fun i => d*(f i-g i*s)) = d*(mix u v z f-mix u v z g*s) := by
  unfold mix
  ring

theorem Form.red (l : Form) (hu : Red O u U) (hv : Red O v V) (hz : Red O z Z) :
    Red O (l.alpha u v z) (l.alpha U V Z) :=
  red_mix hu hv hz (fun _ _ => Red.nat O _)

variable {δ : K} {x : ℕ → ResidueField O} [CharP (ResidueField O) 7] [CharZero K]
    (y : Window O h u v 1 z a b U V 1 Z)
    (hs : Scaled O h (point h) a⁻¹ b⁻¹ δ x) {l' : Form}

include y hs

theorem read_all (hl : l'.Verified) :
    Red O (δ^l'.w*(2*l'.botValue h u v z-l'.alpha u v z*(point h).s))
      (l'.beta (tuple x) U V Z) := by
  rw [(Cubic.measured h l').interpolate,Form.alpha,← mix_sub]
  exact red_mix y.rp y.rq y.rz (fun _ hi => read_low y hs hl hi)

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
