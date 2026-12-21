module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualFarRead

/-! # Nonvanishing of the transverse direction from two translated coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

variable {δ : K} {I J : ResidueField O}

variable {ε : K} {R : ResidueField O}


variable {η : Point (ResidueField O)}

namespace Far

set_option maxRecDepth 12000

theorem clip52 : fits 0 (rhs 52) ∧
    crop (keep 0) (rhs 52) =
    [((2,0,0,0,0,0,0),3)] := by decide +kernel

theorem clip53 : fits 0 (rhs 53) ∧
    crop (keep 0) (rhs 53) =
    [((2,0,0,0,0,0,0),2)] := by decide +kernel

theorem clip58 : fits 0 (rhs 58) ∧
    crop (keep 0) (rhs 58) =
    [((0,0,0,0,1,0,0),1)] := by decide +kernel

theorem fits59 : fits 0 (rhs 59) := by decide +kernel

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

namespace Frame
variable (fr : Frame O h v z ξ δ p e S T A B F η R)
include fr

theorem c_zero : η.c = 0 := by
  have ht := fr.cross clip58.1 fits59
  rw [clip58.2] at ht
  simpa [sumTerms,lead,slot] using ht

theorem nonzero (hs : η.s = 0) (ht : η.t = 0) (ha : η.a = 0) (hb : η.b = 0) : False := by
  have hn := fr.active hs ht ha hb fr.c_zero
  have he := fr.nz
  have hd := fr.st.nz
  have hr : Red O ((e*δ⁻¹^4)⁻¹) (1/R) :=
    (Red.one O).solve fr.last hn (by field_simp) (by field_simp)
  have hh : (e*δ⁻¹^4)⁻¹*(p^0*e) = δ^4 := by field_simp
  have h₀ := fr.read clip52.1
  have h₁ := fr.read clip53.1
  rw [clip52.2] at h₀
  rw [clip53.2] at h₁
  simp [sumTerms,lead,slot,hs] at h₀ h₁
  rw [pow_zero,one_mul] at hh
  have hS : S = 0 := by
    have h₂ := fr.s
    rw [hs] at h₂
    have h₃ := fr.st.first.s.pow 2
    rw [mul_pow,← pow_mul] at h₃
    exact eq_zero_of_pow_eq_zero (h₃.unique (lower hr h₂ hh))
  have hp := fr.precision (n:=0) (by decide) (by simp)
  rw [pow_zero,one_mul] at hp
  have h₄ := lower hr h₀ hh
  have h₅ := lower hr h₁ hh
  have h₆ : Red O (δ^4*out ξ 52) (3*S^2) := by simpa [hS] using h₄
  have hz (a : K) (D : ResidueField O) (h₁ : Red O (δ^2*a) D) (h₂ : Red O (e*a) 0) : D = 0 :=
    h₁.unique (Fold.lower hd fr.st.small (lower hr h₂ hh) (by decide : 2 < 4))
  rcases (fr.st.bottom (shrink hp hr hh) h₆ h₅).2 with h|h|h
  · exact h (hz _ _ fr.st.first.t (ht ▸ fr.t))
  · exact h (hz _ _ fr.st.first.a (ha ▸ fr.a))
  exact h (hz _ _ fr.st.first.b (hb ▸ fr.b))

end Frame

end Far

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
