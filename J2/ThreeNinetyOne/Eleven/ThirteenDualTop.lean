module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualStage

/-! # The two highest coefficients and a criterion using the next two -/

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

set_option maxRecDepth 12000 in
theorem upper_terms :
    regular (rhs 54) ∧ regular (rhs 55) ∧ head (rhs 54) = 0 ∧ head (rhs 55) = 0 ∧
      mark 0 (rhs 54) = 4 ∧ mark 1 (rhs 54) = 0 ∧ mark 2 (rhs 54) = 0 ∧
        mark 3 (rhs 54) = 0 := by
  decide +kernel

namespace Stage

variable (st : Stage O h v z ξ δ S T A B F)
include st

theorem scaled (hi : i < 14)
    (drop : ∀ m, allowed 1 m → ¬useMon m → Red O (δ^i*ξ.value m) 0) :
    Precision O h ξ (δ^i) := by
  have ht := st.six.pow 7
  rw [mul_pow,← pow_mul] at ht
  exact ⟨⟨st.src.small,Fold.lower st.nz st.small st.seven hi,drop⟩,
    Fold.lower st.nz st.small ht hi⟩

theorem initial : Precision O h ξ (δ^2) :=
  st.scaled (by decide) fun m hm hd => st.first.higher st.src.small
    (by unfold allowed at hm; unfold useMon level at hd; unfold front; omega)
    (by unfold useMon at hd; omega)

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem top : F.coeff 12 = 0 ∧ F.coeff 11 = 4*S := by
  obtain ⟨ha,hb,h₁,h₂,hs,ht,hu,hv⟩ := upper_terms
  have h₃ := st.first.read st.src.small ha
  have h₄ := st.first.read st.src.small hb
  simp only [h₁,linearPart,hs,ht,hu,hv,Int.cast_ofNat,Int.cast_zero,mul_zero,
    zero_mul,add_zero,sub_zero] at h₃
  rw [h₂,Int.cast_zero,sub_zero] at h₄
  have h₅ := st.src.shift st.initial (by decide : 3 < 4)
  have h₆ := st.src.shift st.initial (by decide : 2 < 4)
  have h₇ : Red O (δ^2*translate h.coeff 12) (linearPart (rhs 55) S T A B 0) := by
    change Red O (δ^2*(translate h.coeff 12-Seven.coeffs ξ (rhs 55))) 0 at h₅
    convert h₅.add h₄ using 1 <;> ring
  refine ⟨(st.coeff 3 (by decide)).unique (Fold.lower st.nz st.small h₇ (by decide : 1 < 2)),?_⟩
  refine (st.coeff 2 (by decide)).unique ?_
  change Red O (δ^2*(translate h.coeff 11-Seven.coeffs ξ (rhs 54))) 0 at h₆
  change Red O (δ^2*translate h.coeff 11) _
  convert h₆.add h₃ using 1 <;> ring

theorem pure (ha : F.coeff 10 = 0) (hb : F.coeff 9 = 3*S^2) :
    S = 0 ∧ (T ≠ 0 ∨ A ≠ 0 ∨ B ≠ 0) := by
  obtain ⟨hS,hF⟩ := Fold.pure st.degree st.monic st.top.1 st.top.2 ha hb st.cube st.at25
  refine ⟨hS,?_⟩
  by_contra! hm
  exact st.active hS hm.1 hm.2.1 hm.2.2 hF

theorem bottom (pr : Precision O h ξ (δ^4))
    (ha : Red O (δ^4*out ξ 52) (3*S^2)) (hb : Red O (δ^4*out ξ 53) D) :
    S = 0 ∧ (T ≠ 0 ∨ A ≠ 0 ∨ B ≠ 0) := by
  have hu := st.src.shift pr (by decide : 0 < 4)
  have hv := st.src.shift pr (by decide : 1 < 4)
  change Red O (δ^4*(translate h.coeff 9-out ξ 52)) 0 at hu
  change Red O (δ^4*(translate h.coeff 10-out ξ 53)) 0 at hv
  have ht : Red O (δ^4*translate h.coeff 10) D := by
    convert hv.add hb using 1 <;> ring
  refine st.pure ((st.coeff 1 (by decide)).unique
    (Fold.lower st.nz st.small ht (by decide : 3 < 4))) ((st.coeff 0 (by decide)).unique ?_)
  change Red O (δ^4*translate h.coeff 9) _
  convert hu.add ha using 1 <;> ring

end Stage

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
