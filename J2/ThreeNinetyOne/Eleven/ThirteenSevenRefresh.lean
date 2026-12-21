module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenQuiet

/-! # Replacing the intermediate series through weight eighteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed Jet.Last
namespace Seven.Last

abbrev Layer := Narrow.Layer layout

def block (f : ℕ → Terms) (i : ℕ) : Layer := input (f i) (lit 0)

variable {δ : K} {ξ : Point K} {fr : Frame 18 O ξ (δ^18) 1 (fun _ => 0)}
    [CharP (ResidueField O) 7]

theorem refresh {r : Layer} {t : Terms} (hδ : δ ≠ 0) (hs : Red O δ⁻¹ 0)
    (ht : Tracks fr r a) (hv : Quiet 18 (r-input t (lit 0))) :
    Tracks fr (input t (lit 0)) a := by
  have hf : Tracks fr (input t (lit 0)) (coeffs ξ t) := fixed fr rfl
  have hh := quiet (ht.sub hf) hv
  apply hf.replace _ hh
  simpa only [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hδ),mul_zero] using (hs.pow 18).mul hh

variable {f₁ g₁ w₁ p₁ : ℕ → Layer}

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

end Seven.Last

end Thirteen

end J2.ThreeNinetyOne.Eleven
