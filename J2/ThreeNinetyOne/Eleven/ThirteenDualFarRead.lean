module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualFarTerms

/-! # Precision estimates through the second pole order -/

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

theorem lower (hd : Red O d D) (ha : Red O (q*a) 0) (he : d*q = u) :
    Red O (u*a) 0 := by
  rw [← he,mul_assoc]
  simpa only [mul_zero] using hd.mul ha

theorem shrink (pr : Precision O h ξ q) (hd : Red O d D) (he : d*q = u) :
    Precision O h ξ u :=
  ⟨⟨pr.small,lower hd pr.seven he,fun m hm hr => lower hd (pr.drop m hm hr) he⟩,
    lower hd pr.sixth he⟩

theorem eligible (hn : n ≤ 2) (hm : allowed 1 m) (hd : ¬useMon m) : valid n m := by
  unfold allowed at hm
  unfold useMon level at hd
  unfold valid size
  by_cases he : front m = m.1
  · rw [ite_eq_left he]
    unfold front at he
    unfold front level
    omega
  rw [ite_eq_right he]
  unfold front at he
  unfold front level
  omega

theorem discard (hn : n = 2 → η.s = 0) (hd : ¬useMon m) (hl : n ≤ 2) :
    (if keep n m then lead η m else 0) = 0 := by
  simp only [keep,decide_eq_true_eq]
  by_cases he : front m = m.1
  · simp only [size,ite_eq_left he]
    split
    · next h₁ =>
        unfold useMon at hd
        have h₂ := hn (by omega)
        unfold front at he
        simp [lead,slot,show m.2.1 = 0 by omega,show m.2.2.1 = 0 by omega,
          show m.2.2.2.1 = 0 by omega,show m.2.2.2.2.1 = 0 by omega,h₂]
    rfl
  simp only [size,ite_eq_right he]
  unfold useMon at hd
  rw [ite_eq_right (by omega)]

def fits (n : ℕ) (τ : Terms) := ∀ p ∈ τ, valid n p.1

instance (n) (τ) : Decidable (fits n τ) := by unfold fits; infer_instance

namespace Frame
variable (fr : Frame O h v z ξ δ p e S T A B F η R)
include fr

theorem thin (ha : Red O (δ^14*a) D) (hn : n ≤ 2) :
    Red O (p^n*e*a) 0 := by
  have hu := Fold.lower fr.st.nz fr.st.small ha (show 2*n+4 < 14 by omega)
  apply lower ((fr.big.gap.pow n).mul fr.last) hu
  have hd := fr.st.nz
  rw [pow_add,pow_mul,mul_pow,inv_pow,inv_pow,inv_pow]
  field_simp

theorem precision (hl : n ≤ 2) (hn : n = 2 → η.s = 0) :
    Precision O h ξ (p^n*e) := by
  have h₆ := fr.st.six.pow 7
  rw [mul_pow,← pow_mul] at h₆
  refine ⟨⟨fr.st.src.small,fr.thin fr.st.seven hl,?_⟩,fr.thin h₆ hl⟩
  intro m hm hd
  have ht := fr.term (eligible hl hm hd)
  rwa [discard (η:=η) hn hd hl] at ht

theorem read (hh : fits n (rhs i)) :
    Red O (p^n*e*out ξ i) (sumTerms (lead η) (crop (keep n) (rhs i))) :=
  limit_crop fun r hr => fr.term (hh r hr)

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem cross (ha : fits 0 (rhs 58)) (hb : fits 0 (rhs 59)) :
    sumTerms (lead η) (crop (keep 0) (rhs 58)) = 0 :=
  (fr.read ha).unique (fr.st.src.cross_zero (fr.precision (by decide) (by simp)) (fr.read hb))

theorem response (hi : i < 10) (ha : fits 1 (rhs (42+i))) :
    sumTerms (lead η) (crop (keep 1) (rhs (42+i))) = 0 :=
  (fr.read ha).unique (fr.st.src.response (fr.precision (by decide) (by simp)) hi)

end Frame

end Far

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
