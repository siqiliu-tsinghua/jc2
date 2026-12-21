module

public import J2.ThreeNinetyOne.Eleven.ThirteenRefresh

/-! # The shifted coefficient of the exact degree 98 identity -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed Check.LinearMod
namespace Jet.Last

variable {δ : K} {ξ : Point K} {γ : Mode} {x : ℕ → ResidueField O}

theorem shifted (p q : K[X]) :
    (X^49*p*q).coeff 98 = (p*q).coeff 49 := by
  rw [mul_assoc,show 98 = 49+49 from rfl,coeff_X_pow_mul]

theorem final_eq (f g w : K[X]) (hw : f^5-g^4 = X^49*w) :
    finalRow f.coeff g.coeff (g^7).coeff w.coeff = check98 f g := by
  have hg : conv (pow6 (g^7).coeff) (conv g.coeff g.coeff) = (g^44).coeff := by
    rw [pow6_eq,conv_eq,conv_eq,show (g^7)^6*(g*g) = g^44 by ring]
  have ht : (fun i => ((2:ℕ):K)*g.coeff i-der g.coeff i) = (2*g-GD.radial g).coeff := by
    funext i
    rw [coeff_sub,coeff_ofNat_mul,der_eq,Nat.cast_ofNat]
  unfold finalRow
  dsimp only
  rw [hg,ht]
  simp only [pow4_eq,conv_eq,check98,hw,shifted]
  have ha : (X^49*w).coeff 49 = w.coeff 0 := by
    simpa only [zero_add] using (coeff_X_pow_mul w 49 0)
  rw [ha,show w*((2*g-GD.radial g)*g^44) =
    2*(w*g^45)-w*(GD.radial g*g^44) by ring,coeff_sub,coeff_ofNat_mul]
  ring

variable [CharP (ResidueField O) 7]
    {fr : Frame .cube O ξ (δ^6) 3 x} {f₁ g₁ w₁ p₁ : ℕ → Layer}

theorem final_track
    (hf : Match (Tracks fr) 50 f₁ f.coeff) (hg : Match (Tracks fr) 50 g₁ g.coeff)
    (hw : Match (Tracks fr) 50 w₁ (g^7).coeff) (hp : Match (Tracks fr) 50 p₁ w.coeff) :
    Tracks fr (finalRow f₁ g₁ w₁ p₁) (finalRow f.coeff g.coeff (g^7).coeff w.coeff) := by
  let T := rules fr
  have ht := T.times (T.sixth hw) (T.times hg hg)
  have hu : Match (Tracks fr) 50 (fun i => ((2:ℕ):Layer)*g₁ i-der g₁ i)
      (fun i => ((2:ℕ):K)*g.coeff i-der g.coeff i) :=
    fun i hi => T.sub (T.mul (T.num 2) (hg i hi)) (T.derivative hg i hi)
  exact T.sub (T.times hp (T.times hu ht) 49 (by decide))
    (T.mul (hp 0 (by decide)) (T.times (T.fourth hf) ht 49 (by decide)))

theorem sub_track (hf : Match (Tracks fr) 99 f₁ f.coeff)
    (hg : Match (Tracks fr) 99 g₁ g.coeff) (hw : f^5-g^4 = X^49*w) (hi : i < 50) :
    Tracks fr (difference f₁ g₁ i) (w.coeff i) := by
  have he := ((rules fr).times ((rules fr).fourth hf) hf (i+49) (by omega)).sub
    ((rules fr).fourth hg (i+49) (by omega))
  rw [pow4_eq,conv_eq,← pow_succ,show 4+1 = 5 from rfl,pow4_eq,← coeff_sub,hw,coeff_X_pow_mul] at he
  exact he

end Jet.Last

end Thirteen

end J2.ThreeNinetyOne.Eleven
