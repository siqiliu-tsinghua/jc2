module

public import J2.FivePair.Branches

/-! # Separating the two fivefold contributions in the three rows -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}


/-- The three rows needed from the horizontal estimate, independently of
the number of horizontal places. -/
structure Tests (P Q : Plane K) : Prop where
  fifth : ∀ j < 2, AtIndex P (y K^j*Q) 48 256 5 0
  sixth : ∀ j < 5, Test P Q 48 256 6 j
  ninth : ∀ j < 2, AtIndex (P^2) (y K^j*Q^2) 96 256 9 0

structure PairRows (P Q : Plane K) (f : Polynomial K) (J t : K)
    (L M H U V W : Plane K → K) : Prop where
  data : Face 4 5 4 3 12 P Q f J
  tn : t ≠ 0
  left : f.rootMultiplicity 0 = 5
  right : f.rootMultiplicity t = 5
  rest : ∀ b : K, b ≠ 0 → b ≠ t → f.rootMultiplicity b ≤ 1
  bounds : Tests P Q
  zero : BranchRows (center 0 P) (center 0 Q) L M H
  other : BranchRows (center t P) (center t Q) U V W

variable [CharZero K] [IsAlgClosed K]

namespace PairRows

theorem of_tests (g : Face 4 5 4 3 12 P Q f J) (ht : t ≠ 0)
    (h₀ : f.rootMultiplicity 0 = 5) (h₁ : f.rootMultiplicity t = 5)
    (hs : ∀ b : K, b ≠ 0 → b ≠ t → f.rootMultiplicity b ≤ 1) (h : Tests P Q) :
    ∃ L M H U V W, PairRows P Q f J t L M H U V W := by
  obtain ⟨L,M,H,hu⟩ := BranchRows.exists_at g h₀
  obtain ⟨U,V,W,hv⟩ := BranchRows.exists_at g h₁
  exact ⟨_,_,_,_,_,_,g,ht,h₀,h₁,hs,h,hu,hv⟩

theorem get (g : Data 4 5 4 3 12 1 P Q R f J) (ht : t ≠ 0)
    (h₀ : f.rootMultiplicity 0 = 5) (h₁ : f.rootMultiplicity t = 5)
    (hs : ∀ b : K, b ≠ 0 → b ≠ t → f.rootMultiplicity b ≤ 1) :
    ∃ P' Q' L M H U V W, PairRows P' Q' f J t L M H U V W := by
  obtain ⟨P',Q',R',g',h⟩ := FivePair.choose g (z := 0) (by omega) (by omega)
  exact ⟨P',Q',of_tests g'.toFace ht h₀ h₁ hs
    ⟨fun _ hj => fifth g' h hj 256,fun _ hj => tests g' h₀ h hj 256,
     fun _ hj => ninth g' h hj 256⟩⟩

variable (h : PairRows P Q f J t L M H U V W)
include h

theorem basic {A B : Plane K → K}
    (hA : Functional (center 0 P) (center 0 Q) 20 256 i A)
    (hB : Functional (center t P) (center t Q) 20 256 i B)
    (hi : i ≤ 6) (hg : AtIndex P (G*Q) 48 256 i 0) :
    A (center 0 G)+B (center t G) = 0 := by
  have hj : RationalSource P (G*Q) 16 20 3 :=
    ⟨P,1,16,by decide,(pow_one _).symm,rfl,h.data.source.multiple G⟩
  exact pair_sum h.data.first h.data.monic h.data.degree (by decide) (by decide)
    (by omega) h.tn h.left h.right (by decide) h.rest hj (by decide) (by omega) hA hB hg

theorem low : L 1 = 0 ∧ U 1 = 0 := by
  have hb (j : ℕ) (hj : j < 2) := h.basic h.zero.five h.other.five (by decide)
    (h.bounds.fifth j hj)
  have h₀ := hb 0 (by decide)
  simp only [pow_zero,map_one] at h₀
  have h₁ := hb 1 (by decide)
  rw [h.zero.five.shift_zero (by decide),h.other.five.shift (by decide),
    h.zero.vanish_y,h.other.vanish_y,zero_add,zero_add] at h₁
  have ha := (mul_eq_zero.mp h₁).resolve_left h.tn
  exact ⟨by rwa [ha,add_zero] at h₀,ha⟩

theorem middle (hj : j < 5) : M (center 0 (y K^j))+V (center t (y K^j)) = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨G,b,hG,hb,hg⟩ := h.bounds.sixth j hj
    have he := h.basic h.zero.six h.other.six le_rfl hg
    rw [h.zero.six.correct (by decide) (h.zero.vanish_x h.low.1) hG,
      h.other.six.correct (by decide) (h.other.vanish_x h.low.2) hG] at he
    by_cases hz : j = 0
    · rw [hb hz] at he
      linear_combination he
    linear_combination he + b * ih (j-1) (by omega) (by omega)

theorem high (hj : j < 2) : H (center 0 (y K^j))+W (center t (y K^j)) = 0 := by
  have hj' := ((h.data.source.power 2).denominator (by decide : 0 < 2)).multiply (y K^j)
  have hH := h.zero.nine
  have hW := h.other.nine
  rw [← map_pow,← map_pow] at hH hW
  exact pair_sum (show border (P^2) = f^8 by rw [map_pow,h.data.first,← pow_mul])
    h.data.monic h.data.degree (by decide) (by decide) (by decide)
    h.tn h.left h.right (by decide) h.rest hj' (by decide) (by decide) hH hW
    (h.bounds.ninth j hj)

end PairRows

namespace PairRows

variable (h : PairRows P Q f J t L M H U V W)
include h

theorem leading : M (y K^2)+V (y K^2) = 0 ∧ t*M (y K) = 3*M (y K^2) ∧
    t*V (y K) = -3*V (y K^2) := by
  have h₁ := h.middle (j := 1) (by decide)
  have h₂ := h.middle (j := 2) (by decide)
  have h₃ := h.middle (j := 3) (by decide)
  have h₄ := h.middle (j := 4) (by decide)
  rw [h.zero.six.shift_zero (by decide),h.other.six.shift (by decide)] at h₁
  rw [h.zero.six.shift2 (by decide),h.other.six.shift2 (by decide)] at h₂
  rw [h.zero.shift3,h.other.shift3] at h₃
  rw [h.zero.shift4,h.other.shift4] at h₄
  have he : t*V (y K) = -3*V (y K^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h.tn)
    linear_combination h₄ - t*h₃
  have hf : t^2*V 1 = 6*V (y K^2) := by
    apply mul_left_cancel₀ h.tn
    linear_combination h₃ - 3*t*he
  have hg : M (y K^2)+V (y K^2) = 0 := by linear_combination h₂ - hf - 2*he
  exact ⟨hg,by linear_combination t*h₁ - hf - he - 3*hg,he⟩

theorem squared : H 1 + W 1 = 0 ∧ H (y K) + W (y K) + t*W 1 = 0 := by
  have h₀ := h.high (j := 0) (by decide)
  have h₁ := h.high (j := 1) (by decide)
  simp only [pow_zero,map_one] at h₀
  rw [h.zero.nine.shift_zero (by decide),h.other.nine.shift (by decide),← add_assoc] at h₁
  exact ⟨h₀,h₁⟩

end PairRows

end J2.FivePair
